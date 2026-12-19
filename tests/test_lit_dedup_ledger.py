"""Offline regressions for query-coverage evidence and opaque DOI suffixes."""
from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import lit_dedup


class QueryLedgerTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.ledger = self.root / 'docs/literature/state/query_ledger.d'
        self.ledger.mkdir(parents=True)

    def write(self, name, obj):
        (self.ledger / name).write_text(json.dumps(obj), encoding='utf-8')

    def query(self):
        return lit_dedup.check_query_ledger(self.root, 'arxiv', 'goldbach',
                                            '2026-01-01', '2026-12-01')

    def item(self):
        return dict(source='arxiv', query='goldbach', date_from='2026-01-01',
                    date_to='2026-12-31', exhausted=True)

    def test_corrupt_shards_do_not_hide_a_valid_ledger(self):
        for index, obj in enumerate(([], None, 7, {'queries': None}, {'queries': 3},
                                     {'queries': 'invalid'}, {'queries': {'q': 'invalid'}})):
            self.write(f'bad-{index}.json', obj)
        (self.ledger / 'bad-utf8.json').write_bytes(b'\xff')
        self.write('good.json', {'batch_id': 'real-run', 'queries': [None, [], 7, self.item()]})
        with contextlib.redirect_stderr(io.StringIO()) as err:
            result = self.query()
        self.assertTrue(result['already_covered'])
        self.assertEqual([r['batch_id'] for r in result['prior_runs']], ['real-run'])
        self.assertIn('warning:', err.getvalue())

    def test_only_boolean_true_counts_as_exhausted(self):
        for flag in ('false', 'true', 1, ['true'], {'done': True}, None, False):
            with self.subTest(flag=flag):
                item = self.item()
                item['exhausted'] = flag
                self.write('run.json', {'queries': [item]})
                with contextlib.redirect_stderr(io.StringIO()):
                    result = self.query()
                self.assertFalse(result['already_covered'])
                self.assertIs(result['prior_runs'][0]['exhausted'], False)

    def test_invalid_historical_dates_cannot_claim_coverage(self):
        for low, high in (('0000-99-99', '9999-99-99'), (17, None),
                          ('2026-12-31', '2026-01-01')):
            with self.subTest(low=low, high=high):
                item = self.item()
                item.update(date_from=low, date_to=high)
                self.write('run.json', {'queries': [item]})
                with contextlib.redirect_stderr(io.StringIO()):
                    self.assertFalse(self.query()['already_covered'])

    def test_real_exhausted_unbounded_run_still_covers(self):
        item = self.item()
        item.update(date_from=None, date_to='')
        self.write('run.json', {'queries': [item]})
        result = self.query()
        self.assertTrue(result['already_covered'])
        self.assertIs(result['prior_runs'][0]['exhausted'], True)

    def test_cli_warns_about_bad_history_but_emits_valid_json(self):
        (self.ledger / 'bad.json').write_bytes(b'\xff')
        self.write('bad-shape.json', [])
        script = Path(lit_dedup.__file__).resolve()
        proc = subprocess.run([sys.executable, str(script), '--root', str(self.root),
                               '--check-query', '--source', 'arxiv', '--query', 'goldbach'],
                              capture_output=True, text=True, encoding='utf-8', timeout=30)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertFalse(json.loads(proc.stdout)['already_covered'])
        self.assertIn('warning:', proc.stderr)
        self.assertNotIn('Traceback', proc.stderr)

    def test_request_dates_require_canonical_calendar_dates(self):
        for value in ('2026-W01-1', '20260101', '2026-02-30'):
            with self.subTest(value=value), self.assertRaises(ValueError):
                lit_dedup.check_query_ledger(self.root, 'arxiv', 'goldbach', value)


class DoiSuffixTests(unittest.TestCase):
    def test_significant_trailing_slash_is_preserved(self):
        for raw in ('10.1234/a/', 'doi:10.1234/A/',
                    'https://doi.org/10.1234/a%2F?utm_source=mail#abstract'):
            with self.subTest(raw=raw):
                self.assertEqual(lit_dedup.normalize_doi(raw), '10.1234/a/')

    def test_distinct_suffixes_are_not_exact_duplicates(self):
        with tempfile.TemporaryDirectory() as tmp:
            index = lit_dedup.DedupIndex(Path(tmp))
            index.classify_candidate({'id': 'one', 'doi': '10.1234/a'})
            result = index.classify_candidate({'id': 'two', 'doi': '10.1234/a/'})
            self.assertEqual(result['decision'], 'NEW_CANDIDATE')


if __name__ == '__main__':
    unittest.main()
