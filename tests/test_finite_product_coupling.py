import copy
import importlib.util
from itertools import product
import json
from math import gcd
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "finite_product_coupling.py"
spec = importlib.util.spec_from_file_location("finite_product_coupling", SCRIPT)
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)


class FiniteProductCoupling(unittest.TestCase):
    def verify(self, table, omitted):
        instance = tool.Instance(table, omitted)
        result = instance.construct()
        instance.check(result)
        rows = result["triples"]
        total = result["total"]
        self.assertEqual(total, sum(row[3] for row in rows))
        self.assertEqual(gcd(*(row[3] for row in rows)), 1)
        self.assertTrue(all(type(w) is int and w > 0 for *_, w in rows))
        kept = [set(range(len(table))).difference(part) for part in omitted]
        expected = {(x, y, z) for x, y, z in product(*kept) if table[x][y] == z}
        self.assertCountEqual([tuple(row[:3]) for row in rows], expected)
        for side, allowed in enumerate(kept):
            for label in allowed:
                mass = sum(row[3] for row in rows if row[side] == label)
                self.assertEqual(len(allowed) * mass, total)
        return result

    def test_singleton_and_unrestricted(self):
        self.assertEqual(self.verify(tool.product_table([1]), ([], [], [])),
                         {"total": 1, "triples": [[0, 0, 0, 1]]})
        self.assertEqual(self.verify(tool.product_table([4]), ([], [], []))["total"], 16)

    def test_density_boundary(self):
        # Translation makes the first two single deletions zero.
        table = tool.product_table([7])
        for a, b, c in product([(), (0,)], [(), (0,)], [()] + [(i,) for i in range(7)]):
            self.assertTrue(tool.Instance(table, (a, b, c)).dense)
            self.verify(table, (a, b, c))
        self.verify(tool.product_table([14], 9), ([0, 1], [2, 4], [2, 10]))

    def test_product_with_different_side_sizes(self):
        table = tool.product_table([2, 2, 4], 7)
        for x, y in product(range(16), repeat=2):
            z = table[x][y]
            for d, stride in [(2, 8), (2, 4), (4, 1)]:
                self.assertEqual((x // stride + y // stride + z // stride) % d, (7 // stride) % d)
        self.verify(table, ([], [1, 8], [0]))

    def test_asymmetric_latin_square(self):
        table = [[(3 * x - y + 2) % 8 for y in range(8)] for x in range(8)]
        self.verify(table, ([4], [3], [2]))

    def test_reject_corrupted_certificates(self):
        instance = tool.Instance(tool.product_table([7]), ([0], [0], [1]))
        cert = instance.construct()
        for replacement in (0, -1, True, 1.5, 1):
            bad = copy.deepcopy(cert)
            bad["triples"][0][-1] = replacement
            with self.assertRaises(ValueError):
                instance.check(bad)
        rows = cert["triples"]
        for change in (rows[1:], rows + rows[:1], [[1, 1, 1, 6]] + rows[1:]):
            with self.assertRaises(ValueError):
                instance.check(dict(cert, triples=change))
        with self.assertRaises(ValueError):
            instance.check(dict(cert, total=cert["total"] + 1))
        instance.check(dict(cert, triples=rows[::-1]))

    def test_invalid_inputs(self):
        for bad in ([], [[0, 1], [0, 1]], [[0, 0], [1, 1]], [[True]], [[0, 1]]):
            with self.assertRaises(ValueError):
                tool.Instance(bad)
        for bad in ([2], [0, 0], [0, 1], [True], [-1]):
            with self.assertRaises(ValueError):
                tool.Instance(tool.product_table([2]), (bad, [], []))
        for orders, target in (([0], 0), ([], 0), ([2], 2), ([tool.MAX_ORDER + 1], 0)):
            with self.assertRaises(ValueError):
                tool.product_table(orders, target)

    def test_sparse_inconclusive(self):
        for n, omitted in [(2, ([], [], [1])), (6, ([], [0, 2], [0, 2]))]:
            instance = tool.Instance(tool.product_table([n]), omitted)
            self.assertFalse(instance.dense)
            with self.assertRaises(tool.Inconclusive):
                instance.construct()
        # A valid sparse certificate can still be checked independently.
        tool.Instance(tool.product_table([2]), ([], [], [1])).check(
            {"total": 2, "triples": [[0, 0, 0, 1], [1, 1, 0, 1]]})

    def test_cli(self):
        def run(*args):
            return subprocess.run([sys.executable, str(SCRIPT), *args],
                                  capture_output=True, text=True, timeout=20)

        with tempfile.TemporaryDirectory() as d:
            cert = Path(d) / "cert.json"
            table = Path(d) / "table.json"
            table.write_text(json.dumps(tool.product_table([7])), encoding="utf-8")
            result = run("--orders", "7", "--omit-a", "0", "--omit-b", "0", "--omit-c", "1")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout)["total"], 168)
            cert.write_text(result.stdout, encoding="utf-8")
            checked = run("--latin", table, "--omit-a", "0", "--omit-b", "0",
                          "--omit-c", "1", "--check", cert)
            self.assertEqual(checked.returncode, 0, checked.stderr)
            self.assertEqual(json.loads(checked.stdout), {"valid": True, "legal_triples": 31})
            self.assertEqual(run("--orders", "7", "--check", cert).returncode, 2)
            self.assertEqual(run("--orders", "2", "--omit-c", "1").returncode, 1)
            self.assertEqual(run("--latin", table, "--target", "0").returncode, 2)


if __name__ == "__main__":
    unittest.main()
