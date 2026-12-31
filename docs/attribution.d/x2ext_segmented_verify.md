# Segmented Chebyshev endpoint verification

This tool independently generates primes and prime powers in segments. Within each reduced residue class it checks the old and new cumulative sums at a jump. It checks the initial point and each segment endpoint as well.

For a constant cumulative sum, the signed normalized discrepancy is decreasing, so bounding its absolute value requires the two endpoints. Decimal logarithms are correctly rounded and the immediately adjacent decimal values bracket the exact logarithm. After rounding outward to fixed-point integers, additions and squared comparisons are exact. The threshold refers to |φ(q)ψ(x;q,a)−x|/(φ(q)√x).

Example bounded run:

    python research_handoff/tools/x2ext_segmented_verify.py --limit 10000

For a larger job, use --checkpoint with a path in a writable working directory. Use only a checkpoint created by the program for the same bound and interval. --stop-after bounds the number of segments in a run. It prints the verified prefix. Rerunning with the same checkpoint continues at the next position. A full certificate is reported only after verifying the final endpoint.

The implementation was written independently with GPT-6.2-Sol in OpenAI Codex, prompted by the x2ext handoff. The full historic target of 12,345,000,000,000 is not claimed here. The Python reference implementation prioritizes demonstrable coverage and numerical enclosure.
