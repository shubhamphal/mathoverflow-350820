# mathoverflow-350820

Lean 4 formalization and companion paper resolving MathOverflow question 350820
(Sebastien Palcoux, January 20, 2020) in the affirmative and characterizing
maximality and intermediate-subfactor lattices for Popa diagonal subfactors of
type `II_1` factors.

## Main Results

- **Affirmative answer to MathOverflow 350820**
  (`Mathoverflow350820.mathoverflow_350820`,
  `Mathoverflow350820.infinite_family_maximal_nonirreducible_subfactors`):
  for every integer `n >= 3` there exists a finite-index maximal type `II_1`
  subfactor `N <= M` with commutative `n`-dimensional relative commutant
  `N' cap M` (strictly excluding both depth-1 matrix amplifications and
  two-sided Temperley-Lieb-Jones subfactors, which have `dim(N' cap M) = 2`).
- **Diagonal Galois correspondence and graded factor structure**
  (`Mathoverflow350820.diagonal_galois_correspondence`,
  `Mathoverflow350820.graded_factor_structure`): for any standard type `II_1`
  factor `Q` and `n`-tuple `alpha` of trace-preserving automorphisms, the
  intermediate type `II_1` subfactors `N(Q; alpha) <= P <= M_n(Q)` correspond
  bijectively to finite-dimensional `Out(Q)`-graded factor `*`-subalgebras of
  `M_n(C)`, each governed by an `H^3`-liftable double-product factorization.
- **Maximality criteria, continuum dichotomy, and `H^3` obstruction**
  (`Mathoverflow350820.general_diagonal_dichotomy`,
  `Mathoverflow350820.diagonal_isMaximal_iff_biIndecomposable`,
  `Mathoverflow350820.diagonal_intermediate_two_or_continuum`,
  `Mathoverflow350820.connes_clock_diagonal_isMaximal_iff_prime`): every
  diagonal subfactor has either no proper intermediate subfactors or a
  `[0, pi)`-indexed continuum of them; for cocycle-free outer actions
  maximality is equivalent to combinatorial bi-indecomposability, while Connes
  `m`-ray star clock actions (with `m >= 2`) yield maximal diagonal subfactors
  of index `m^2` with `dim(N' cap M) = m` if and only if `m` is prime.
- **Combinatorial bi-indecomposability classification**
  (`Mathoverflow350820.diagonal_two_biIndecomposable_iff`,
  `Mathoverflow350820.diagonal_prime_biIndecomposable_iff`,
  `Mathoverflow350820.biIndecomposable_of_asymmetricSidon`,
  `Mathoverflow350820.composite_and_small_group_phenomena`): sharp criteria at
  two strands and prime strand count, the asymmetric Sidon sufficiency
  criterion (realized by `g_i = 2^i - 1 mod 2^n` in `Z / 2^n Z`), universal
  non-bi-indecomposability of injective `(p - 1)`-tuples in `Z / p Z` for every
  prime `p >= 5`, and explicit composite-index and small-group examples over
  `Z`, `Z / 4 Z`, and `S_3`.

## Repository Layout

- `Mathoverflow350820.lean` -- self-contained proofs of all 17 exported
  theorems and 40 public definitions (standard axioms `propext`,
  `Classical.choice`, `Quot.sound` only; zero `sorry`).
- `Challenge.lean` -- public definitions and theorem statements with `sorry`
  placeholders for kernel-level verification via `comparator.json`.
- `Solution.lean` -- solution entrypoint re-exporting `Mathoverflow350820`.
- `paper/mathoverflow_350820.tex`, `paper/mathoverflow_350820.pdf` --
  companion mathematical paper.
- `formalization.yaml` -- project and alignment metadata.

## Building

```sh
lake exe cache get
lake build
```

## Submission

Palomar registry submission form: https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
