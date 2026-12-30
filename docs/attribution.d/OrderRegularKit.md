# Order-regular binary matrices

Original construction and Lean formalization by @allezgavin with OpenAI Codex, Apache-2.0.

The matrix condition follows [Hollanders, Gerencsér, Delvenne and Jungers, Definition 1](https://arxiv.org/abs/1407.4293). The last row serves as its own successor. For two or more rows, applying the separation condition to the last pair forces those rows to differ.

Group binary words by their weight and the sum of their prefix sums. The prefix paths of two distinct words in one class must cross in both directions. Displaying the parity before and after each step gives two views of a letter that separate it from any other letter in the class. A reflected Gray traversal changes one digit at a time. For pairs that differ only at the changed digits, three tests on the bits of a local coloring provide a separating column.

The examples instantiate the finite construction and exclude an upper bound by any fixed multiple of a smaller exponential. These results concern the matrix condition alone. The only dependency is Mathlib. No third-party Lean code was copied.
