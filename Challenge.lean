module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

@[expose] public section

set_option maxSynthPendingDepth 3

universe u v

namespace Mathoverflow350820

open _root_ renaming NormedAddCommGroup → NACG, CompleteSpace → CSp, VonNeumannAlgebra → VNA,
 Finset → Fs, Fintype → Ft, Subgroup → Sg, Matrix → Mx
open Complex VonNeumannAlgebra StarAlgEquiv Multiplicative
open Fintype (card)
open Finset (range univ)
open Matrix (single diagonal)
open Module (finrank)
open Submodule (span starProjection orthogonalProjection topologicalClosure)
open ContinuousLinearMap (adjoint IsPositive)
open VonNeumannAlgebra (commutant toStarSubalgebra)
open StarSubalgebra (toSubalgebra)
open Subalgebra (toSubmodule)
open TopologicalSpace (SeparableSpace)
open Function (Injective Surjective Bijective)
open Equiv (Perm swap)
open Real (sqrt pi)
open Set (Ico)
open Filter (Tendsto)
open Finsupp (domLCongr equivMapDomain)
open scoped ComplexOrder ComplexConjugate InnerProductSpace

def OpLe {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : H →L[ℂ] H) : Prop :=
  (b - a).IsPositive

def IsFactor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Prop :=
  Nontrivial H ∧ ∀ z : H →L[ℂ] H, z ∈ M → z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)

def IsFaithfulNormalTracialState {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  τ 1 = 1 ∧
  (∀ a ∈ M, ∀ b ∈ M, τ (a + b) = τ a + τ b) ∧
  (∀ (c : ℂ), ∀ a ∈ M, τ (c • a) = c * τ a) ∧
  (∀ a ∈ M, ∀ b ∈ M, τ (a * b) = τ (b * a)) ∧
  (∀ a ∈ M, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0) ∧
  (∀ a ∈ M, τ (star a * a) = 0 → a = 0) ∧
  (∀ (S : Set (H →L[ℂ] H)) (a : H →L[ℂ] H),
    S.Nonempty → DirectedOn OpLe S →
    (∀ b ∈ S, b ∈ M ∧ b.IsPositive) →
    a ∈ M → a.IsPositive →
    (∀ b ∈ S, OpLe b a) →
    (∀ c ∈ M, (∀ b ∈ S, OpLe b c) → OpLe a c) →
    IsLUB ((fun b => (τ b).re) '' S) (τ a).re)

def IsII1Factor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  IsFactor M ∧
  ¬ FiniteDimensional ℂ (Subalgebra.toSubmodule M.toStarSubalgebra.toSubalgebra) ∧
  IsFaithfulNormalTracialState M τ

def IsTraceConditionalExpectation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  (∀ x ∈ M, E x ∈ N) ∧
  (∀ y ∈ N, E y = y) ∧
  (∀ x ∈ M, ∀ y ∈ N, τ (E x * y) = τ (x * y)) ∧
  (∀ x ∈ M, x.IsPositive → (E x).IsPositive)

def HasFinitePimsnerPopaIndex {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  ∃ (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (c : ℝ),
    IsTraceConditionalExpectation N M τ E ∧
    0 < c ∧ ∀ x ∈ M, x.IsPositive → OpLe (c • x) (E x)

noncomputable def relCommutant {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  N.commutant.toStarSubalgebra ⊓ M.toStarSubalgebra

def IsIrreducibleSubfactor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) : Prop :=
  ∀ x : H →L[ℂ] H, x ∈ relCommutant N M → ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)

def IsCommutativeRelCommutant {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ relCommutant N M, ∀ y ∈ relCommutant N M, x * y = y * x

def IsMaximalSubfactor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) : Prop :=
  N < M ∧ ∀ P : VonNeumannAlgebra H, N ≤ P → P ≤ M → IsFactor P → P = N ∨ P = M

structure StandardTracialData {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) where
  /-- Cyclic and separating unit trace vector. -/
  omega : H
  /-- Modular conjugation involution. -/
  conjOp : H →ₗᵢ⋆[ℂ] H
  /-- Normalization `‖Ω‖ = 1`. -/
  norm_omega : ‖omega‖ = 1
  /-- Traciality of the vector state `x ↦ ⟪Ω, x Ω⟫_ℂ` on `M`. -/
  trace_mul_comm : ∀ a ∈ M, ∀ b ∈ M, ⟪omega, (a * b) omega⟫_ℂ = ⟪omega, (b * a) omega⟫_ℂ
  /-- Cyclicity: `M Ω` is dense in `H`. -/
  dense_orbit : Dense (Set.range (fun a : M => (a : H →L[ℂ] H) omega))
  /-- Involutivity `J (J ξ) = ξ`. -/
  conjOp_involutive : ∀ ξ : H, conjOp (conjOp ξ) = ξ
  /-- Implementation of the adjoint on the dense orbit `M Ω`. -/
  conjOp_orbit : ∀ a ∈ M, conjOp (a omega) = (star a) omega
  /-- Right-action commutation: `J a J` commutes with `M` for every `a ∈ M`. -/
  conjOp_commute : ∀ a ∈ M, ∀ b ∈ M, ∀ ξ : H,
    conjOp (a (conjOp (b ξ))) = b (conjOp (a (conjOp ξ)))

def StandardTracialData.trace {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} (D : StandardTracialData M)
    (x : H →L[ℂ] H) : ℂ :=
  ⟪D.omega, x D.omega⟫_ℂ

abbrev VNAAut {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Type u :=
  M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra

def IsTracePreservingAut {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} (τ : (H →L[ℂ] H) → ℂ) (α : VNAAut M) : Prop :=
  ∀ x : M.toStarSubalgebra, τ (α x : H →L[ℂ] H) = τ (x : H →L[ℂ] H)

def IsInnerAut {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (α : VNAAut M) : Prop :=
  ∃ u : H →L[ℂ] H, u ∈ M ∧ u * star u = 1 ∧ star u * u = 1 ∧
    ∀ x : M.toStarSubalgebra, (α x : H →L[ℂ] H) = u * (x : H →L[ℂ] H) * star u

def SameOutClass {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (α β : VNAAut M) : Prop :=
  ∃ u : H →L[ℂ] H, u ∈ M ∧ u * star u = 1 ∧ star u * u = 1 ∧
    ∀ x : M.toStarSubalgebra, (β x : H →L[ℂ] H) = u * (α x : H →L[ℂ] H) * star u

def IsOuterAction {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Type v} [Group G] {M : VonNeumannAlgebra H} (τ : (H →L[ℂ] H) → ℂ)
    (α : G → VNAAut M) : Prop :=
  (∀ x : M.toStarSubalgebra, α 1 x = x) ∧
  (∀ (g₁ g₂ : G) (x : M.toStarSubalgebra), α (g₁ * g₂) x = α g₁ (α g₂ x)) ∧
  (∀ g : G, IsTracePreservingAut τ (α g)) ∧
  (∀ g : G, g ≠ 1 → ¬ IsInnerAut (α g))

theorem bernoulli_ii1_outer_action (G : Type u) [Group G] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (R : VonNeumannAlgebra H) (D : StandardTracialData R) (α : G → VNAAut R),
      IsII1Factor R D.trace ∧ IsOuterAction D.trace α := by
  sorry

theorem connes_clock_factor_properties (m : ℕ) (hm : 2 ≤ m) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (R : VonNeumannAlgebra H) (D : StandardTracialData R) (β : VNAAut R)
      (u₀ : R.toStarSubalgebra),
      IsII1Factor R D.trace ∧ IsTracePreservingAut D.trace β ∧
      (u₀ : H →L[ℂ] H) * star (u₀ : H →L[ℂ] H) = 1 ∧
      star (u₀ : H →L[ℂ] H) * (u₀ : H →L[ℂ] H) = 1 ∧
      (∀ T : R.toStarSubalgebra,
        ((β ^ m) T : H →L[ℂ] H) =
          (u₀ : H →L[ℂ] H) * (T : H →L[ℂ] H) * star (u₀ : H →L[ℂ] H)) ∧
      (β u₀ : H →L[ℂ] H) =
        Complex.exp (2 * pi * Complex.I / (m : ℂ)) • (u₀ : H →L[ℂ] H) ∧
      (∀ j : ℕ, 1 ≤ j → j < m → ¬ IsInnerAut (β ^ j)) := by
  sorry

section

open PiLp renaming ext → pE, norm_sq_eq_of_L2 → pN
open RCLike renaming star_def → sD, conj_conj → rC
open Finset renaming mem_image_of_mem → fI, sum_le_sum → fL, single_le_sum → fS, card_bij → fB,
 prod_eq_one → fO, prod_eq_zero → fZ
open WithLp renaming toLp → tL
open Nat renaming cast_injective → nI, pos_of_ne_zero → nP, eq_zero_of_not_pos → nZ, cast_pos → nC
open Set renaming range → sR
open Complex renaming ofReal_inv → oI, ofReal_natCast → oN

noncomputable def vnaGenerate {H : Type u} [NormedAddCommGroup H]
 [InnerProductSpace ℂ H] [CompleteSpace H] (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H where
 toStarSubalgebra := StarSubalgebra.centralizer ℂ ((S ∪ star S).centralizer)
 centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

abbrev MatrixHilbert (H : Type u) (n : ℕ) : Type u :=
  PiLp 2 (fun _ : Fin n => H)

noncomputable def matProj (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (n : ℕ) (i : Fin n) : MatrixHilbert H n →L[ℂ] H := LinearMap.mkContinuous
 { toFun := fun Ξ => Ξ i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
 1 (fun Ξ => (one_mul ‖Ξ‖).symm ▸ PiLp.norm_apply_le Ξ i)

noncomputable def matIncl (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (n : ℕ) (i : Fin n) : H →L[ℂ] MatrixHilbert H n := (matProj H n i).adjoint

noncomputable def matEntry {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} (X : MatrixHilbert H n →L[ℂ] MatrixHilbert H n) (i j : Fin n) :
 H →L[ℂ] H := (matProj H n i).comp (X.comp (matIncl H n j))

noncomputable def matOfBlocks {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} (B : Fin n → Fin n → (H →L[ℂ] H)) :
 MatrixHilbert H n →L[ℂ] MatrixHilbert H n :=
  ∑ i : Fin n, ∑ j : Fin n, (matIncl H n i).comp ((B i j).comp (matProj H n j))

noncomputable def constDiag {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (n : ℕ) (z : H →L[ℂ] H) : MatrixHilbert H n →L[ℂ] MatrixHilbert H n :=
  matOfBlocks (fun i j => if i = j then z else 0)

noncomputable def scalarMat (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (n : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) :
 MatrixHilbert H n →L[ℂ] MatrixHilbert H n := matOfBlocks (fun i j => (C i j) • (1 : H →L[ℂ] H))

theorem scalarMat_isStarAlgHom {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : ℕ) :
    scalarMat H n 1 = 1 ∧ scalarMat H n 0 = 0 ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℂ,
      scalarMat H n (A + B) = scalarMat H n A + scalarMat H n B) ∧
    (∀ (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ),
      scalarMat H n (c • A) = c • scalarMat H n A) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℂ,
      scalarMat H n (A * B) = scalarMat H n A * scalarMat H n B) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ,
      scalarMat H n (star A) = star (scalarMat H n A)) := by
  sorry

noncomputable def vnaCommutantSet {H : Type u} [NormedAddCommGroup H]
 [InnerProductSpace ℂ H] [CompleteSpace H] (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H :=
  (vnaGenerate S).commutant

noncomputable def matrixVNA {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (Q : VonNeumannAlgebra H) (n : ℕ) : VonNeumannAlgebra (MatrixHilbert H n) :=
  vnaCommutantSet (Set.range fun z : Q.commutant.toStarSubalgebra => constDiag n (z : H →L[ℂ] H))

noncomputable def matrixTrace {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (n : ℕ) (τ : (H →L[ℂ] H) → ℂ)
 (X : MatrixHilbert H n →L[ℂ] MatrixHilbert H n) : ℂ :=
  ((n : ℂ)⁻¹) * ∑ i : Fin n, τ (matEntry X i i)

theorem matrixVNA_isII1Factor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {Q : VonNeumannAlgebra H} (D : StandardTracialData Q)
 (hQ : IsII1Factor Q D.trace) {n : ℕ} (hn : 1 ≤ n) :
 IsII1Factor (matrixVNA Q n) (matrixTrace n D.trace) := by
  sorry

noncomputable def diagEmbed {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {Q : VonNeumannAlgebra H} {n : ℕ} (α : Fin n → VNAAut Q)
 (x : Q.toStarSubalgebra) : MatrixHilbert H n →L[ℂ] MatrixHilbert H n :=
  matOfBlocks (fun i j => if i = j then (α i x : H →L[ℂ] H) else 0)

noncomputable def diagonalSubfactor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (Q : VonNeumannAlgebra H) {n : ℕ} (α : Fin n → VNAAut Q) :
 VonNeumannAlgebra (MatrixHilbert H n) :=
  (vnaGenerate (Set.range (diagEmbed α))).commutant.commutant

theorem diagonalSubfactor_basic {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {Q : VonNeumannAlgebra H} (D : StandardTracialData Q)
 (hQ : IsII1Factor Q D.trace) {n : ℕ} (hn : 1 ≤ n)
 (α : Fin n → VNAAut Q) (hα : ∀ i, IsTracePreservingAut D.trace (α i)) :
 let N := diagonalSubfactor Q α
 let M := matrixVNA Q n
 let τ := matrixTrace n D.trace
 N ≤ M ∧ IsII1Factor N τ ∧ IsII1Factor M τ ∧ HasFinitePimsnerPopaIndex N M τ ∧
 ((∀ i j : Fin n, SameOutClass (α i) (α j) → i = j) →
  (∀ Y : MatrixHilbert H n →L[ℂ] MatrixHilbert H n,
    Y ∈ relCommutant N M ↔ ∃ d : Fin n → ℂ, Y = scalarMat H n (diagonal d)) ∧
  IsCommutativeRelCommutant N M ∧ finrank ℂ (relCommutant N M) = n ∧
  (2 ≤ n → ¬ IsIrreducibleSubfactor N M)) := by
  sorry

def gradedPart {G : Type v} [Group G] [DecidableEq G] {n : ℕ} (g : Fin n → G) (γ : G)
 (C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if (g i)⁻¹ * g j = γ then C i j else 0

def IsGradedStarSubalgebra {G : Type v} [Group G] [DecidableEq G] {n : ℕ} (g : Fin n → G)
 (A : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop := ∀ C ∈ A, ∀ γ : G, gradedPart g γ C ∈ A

def IsGradedFactorSubalgebra {G : Type v} [Group G] [DecidableEq G] {n : ℕ} (g : Fin n → G)
 (A : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop := IsGradedStarSubalgebra g A ∧
  ∀ Z ∈ A, (∀ B ∈ A, Z * B = B * Z) → gradedPart g 1 Z = Z → ∃ c : ℂ, Z = c • 1

noncomputable def gradedOfIntermed {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} (P : VonNeumannAlgebra (MatrixHilbert H n)) :
 StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
 carrier := {C | scalarMat H n C ∈ P}
 mul_mem' {a b} ha hb := Set.mem_of_eq_of_mem (s := (P : Set _))
  ((scalarMat_isStarAlgHom (H := H) n).2.2.2.2.1 a b) (mul_mem ha hb)
 one_mem' :=
  Set.mem_of_eq_of_mem (s := (P : Set _)) (scalarMat_isStarAlgHom (H := H) n).1 (one_mem P)
 add_mem' {a b} ha hb := Set.mem_of_eq_of_mem (s := (P : Set _))
  ((scalarMat_isStarAlgHom (H := H) n).2.2.1 a b) (add_mem ha hb)
 zero_mem' :=
  Set.mem_of_eq_of_mem (s := (P : Set _)) (scalarMat_isStarAlgHom (H := H) n).2.1 (zero_mem P)
 algebraMap_mem' r := Set.mem_of_eq_of_mem (s := (P : Set _))
  ((congrArg (scalarMat H n) (Algebra.algebraMap_eq_smul_one r)).trans
   (((scalarMat_isStarAlgHom (H := H) n).2.2.2.1 r 1).trans
    (congrArg (r • ·) (scalarMat_isStarAlgHom (H := H) n).1)))
  (P.toStarSubalgebra.smul_mem (one_mem P) r)
 star_mem' {a} ha := Set.mem_of_eq_of_mem (s := (P : Set _))
  ((scalarMat_isStarAlgHom (H := H) n).2.2.2.2.2 a) (star_mem ha)

noncomputable def intermedOfGraded {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {G : Type v} [Group G] (Q : VonNeumannAlgebra H) (act : G → VNAAut Q)
 {n : ℕ} (g : Fin n → G) (A : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
 VonNeumannAlgebra (MatrixHilbert H n) := (vnaGenerate (Set.range (diagEmbed (fun i => act (g i))) ∪
 (scalarMat H n '' (A : Set (Matrix (Fin n) (Fin n) ℂ))))).commutant.commutant

theorem diagonal_galois_correspondence {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {G : Type v} [Group G] [DecidableEq G]
 {Q : VonNeumannAlgebra H} (D : StandardTracialData Q) (hQ : IsII1Factor Q D.trace)
 (act : G → VNAAut Q) (hout : IsOuterAction D.trace act) {n : ℕ} (hn : 1 ≤ n) (g : Fin n → G) :
 let N := diagonalSubfactor Q (fun i => act (g i))
 let M := matrixVNA Q n
 (∀ P : VonNeumannAlgebra (MatrixHilbert H n), N ≤ P → P ≤ M →
  IsGradedStarSubalgebra g (gradedOfIntermed P) ∧
  intermedOfGraded Q act g (gradedOfIntermed P) = P) ∧
 (∀ A : StarSubalgebra ℂ (Mx (Fin n) (Fin n) ℂ), IsGradedStarSubalgebra g A →
  N ≤ intermedOfGraded Q act g A ∧ intermedOfGraded Q act g A ≤ M ∧
  gradedOfIntermed (intermedOfGraded Q act g A) = A) ∧
 (∀ A₁ A₂ : StarSubalgebra ℂ (Mx (Fin n) (Fin n) ℂ),
  IsGradedStarSubalgebra g A₁ → IsGradedStarSubalgebra g A₂ →
  (A₁ ≤ A₂ ↔ intermedOfGraded Q act g A₁ ≤ intermedOfGraded Q act g A₂)) ∧
 (∀ A : StarSubalgebra ℂ (Mx (Fin n) (Fin n) ℂ), IsGradedStarSubalgebra g A →
  (∀ Y, Y ∈ relCommutant N (intermedOfGraded Q act g A) ↔
    ∃ C ∈ A, gradedPart g 1 C = C ∧ Y = scalarMat H n C) ∧
  (∀ Y, Y ∈ relCommutant (intermedOfGraded Q act g A) M ↔
    ∃ C : Mx (Fin n) (Fin n) ℂ, (∀ B ∈ A, B * C = C * B) ∧
      gradedPart g 1 C = C ∧ Y = scalarMat H n C) ∧
      (IsFactor (intermedOfGraded Q act g A) ↔ IsGradedFactorSubalgebra g A)) := by
  sorry

def HasDoubleProductFactorization {G : Type v} [Group G] {n : ℕ} (g : Fin n → G) : Prop :=
  ∃ (m d : ℕ) (F : Subgroup G) (_ : Fintype F) (k : Fin m → G) (c : Fin d → G)
 (e : Fin m × F × Fin d ≃ Fin n),
 (2 ≤ card F ∨ (1 < d ∧ d < n)) ∧
 ∀ (s : Fin m) (f : F) (t : Fin d), g (e (s, f, t)) = k s * (f : G) * c t

def IsBiIndecomposable {G : Type v} [Group G] {n : ℕ} (g : Fin n → G) : Prop :=
  ¬ HasDoubleProductFactorization g

def IsLiftedCocycleAction {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {Q : VonNeumannAlgebra H} (τ : (H →L[ℂ] H) → ℂ)
 (F : Type) [Group F] (φ : F → VNAAut Q) (u : F → F → Q.toStarSubalgebra) : Prop :=
  (∀ f : F, IsTracePreservingAut τ (φ f)) ∧
  (∀ x : Q.toStarSubalgebra, φ 1 x = x) ∧
  (∀ f : F, f ≠ 1 → ¬ IsInnerAut (φ f)) ∧
  (∀ f₁ f₂ : F,
 (u f₁ f₂ : H →L[ℂ] H) * star (u f₁ f₂ : H →L[ℂ] H) = 1 ∧
 star (u f₁ f₂ : H →L[ℂ] H) * (u f₁ f₂ : H →L[ℂ] H) = 1) ∧
  (∀ f : F, u 1 f = 1 ∧ u f 1 = 1) ∧
  (∀ (f₁ f₂ : F) (x : Q.toStarSubalgebra),
 (φ f₁ (φ f₂ x) : H →L[ℂ] H) =
  (u f₁ f₂ : H →L[ℂ] H) * (φ (f₁ * f₂) x : H →L[ℂ] H) * star (u f₁ f₂ : H →L[ℂ] H)) ∧
  (∀ f₁ f₂ f₃ : F,
 (φ f₁ (u f₂ f₃) : H →L[ℂ] H) * (u f₁ (f₂ * f₃) : H →L[ℂ] H) =
  (u f₁ f₂ : H →L[ℂ] H) * (u (f₁ * f₂) f₃ : H →L[ℂ] H))

def HasLiftableDoubleProduct {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {Q : VonNeumannAlgebra H} (τ : (H →L[ℂ] H) → ℂ) {n : ℕ}
 (α : Fin n → VNAAut Q) : Prop := ∃ (m d : ℕ) (F : Type) (_ : Group F) (_ : Fintype F)
 (φ : F → VNAAut Q) (u : F → F → Q.toStarSubalgebra)
 (κ : Fin m → VNAAut Q) (γ : Fin d → VNAAut Q) (e : Fin m × F × Fin d ≃ Fin n),
 IsLiftedCocycleAction τ F φ u ∧
 (∀ s : Fin m, IsTracePreservingAut τ (κ s)) ∧
 (∀ t : Fin d, IsTracePreservingAut τ (γ t)) ∧
 (2 ≤ card F ∨ (1 < d ∧ d < n)) ∧
 ∀ (s : Fin m) (f : F) (t : Fin d), SameOutClass (α (e (s, f, t))) ((γ t).trans ((φ f).trans (κ s)))

theorem graded_factor_structure {G : Type v} [Group G] [DecidableEq G] {n : ℕ} (hn : 1 ≤ n)
 (g : Fin n → G) (A : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
 (hA : IsGradedFactorSubalgebra g A) : ∃ (m d : ℕ) (F : Subgroup G) (hF : Fintype F) (ω : F → F → ℂ)
  (k : Fin m → G) (c : Fin d → G) (e : Fin m × F × Fin d ≃ Fin n), 1 ≤ d ∧
  (∀ f₁ f₂ : F, ‖ω f₁ f₂‖ = 1) ∧ (∀ f : F, ω 1 f = 1 ∧ ω f 1 = 1) ∧
  (∀ f₁ f₂ f₃ : F, ω f₂ f₃ * ω f₁ (f₂ * f₃) = ω f₁ f₂ * ω (f₁ * f₂) f₃) ∧
  (finrank ℂ A = d ^ 2 * @card F hF) ∧
  (∀ (s : Fin m) (f : F) (t : Fin d), g (e (s, f, t)) = k s * (f : G) * c t) ∧
  ((1 < finrank ℂ A ∧ finrank ℂ A < n ^ 2) → HasDoubleProductFactorization g) := by
  sorry

end

theorem general_diagonal_dichotomy {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Q : VonNeumannAlgebra H} (D : StandardTracialData Q)
    (hQ : IsII1Factor Q D.trace) {n : ℕ} (hn : 2 ≤ n)
    (α : Fin n → VNAAut Q) (hα : ∀ i, IsTracePreservingAut D.trace (α i)) :
    let N := diagonalSubfactor Q α
    let M := matrixVNA Q n
    let τ := matrixTrace n D.trace
    (IsMaximalSubfactor N M ↔ ¬ HasLiftableDoubleProduct D.trace α) ∧
    (IsMaximalSubfactor N M ∨ ∃ Pfam : Ico (0 : ℝ) pi → VonNeumannAlgebra (MatrixHilbert H n),
        Injective Pfam ∧
        ∀ θ, N < Pfam θ ∧ Pfam θ < M ∧ IsII1Factor (Pfam θ) τ) := by
  sorry

theorem diagonal_isMaximal_iff_biIndecomposable {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {G : Type v} [Group G]
    {Q : VonNeumannAlgebra H} (D : StandardTracialData Q) (hQ : IsII1Factor Q D.trace)
    (act : G → VNAAut Q) (hout : IsOuterAction D.trace act)
    {n : ℕ} (hn : 2 ≤ n) (g : Fin n → G) :
    IsMaximalSubfactor (diagonalSubfactor Q (fun i => act (g i))) (matrixVNA Q n) ↔
      IsBiIndecomposable g := by
  sorry

theorem diagonal_intermediate_two_or_continuum {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {G : Type v} [Group G]
    {Q : VonNeumannAlgebra H} (D : StandardTracialData Q) (hQ : IsII1Factor Q D.trace)
    (act : G → VNAAut Q) (hout : IsOuterAction D.trace act)
    {n : ℕ} (hn : 2 ≤ n) (g : Fin n → G) :
    IsMaximalSubfactor (diagonalSubfactor Q (fun i => act (g i))) (matrixVNA Q n) ∨
      ∃ Pfam : Ico (0 : ℝ) pi → VonNeumannAlgebra (MatrixHilbert H n),
        Injective Pfam ∧
        ∀ θ, diagonalSubfactor Q (fun i => act (g i)) < Pfam θ ∧
          Pfam θ < matrixVNA Q n ∧ IsII1Factor (Pfam θ) (matrixTrace n D.trace) := by
  sorry

theorem connes_clock_diagonal_isMaximal_iff_prime (m : ℕ) (hm : 2 ≤ m) :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ),
        IsII1Factor M τ ∧ IsII1Factor N τ ∧ N ≤ M ∧ HasFinitePimsnerPopaIndex N M τ ∧
        IsCommutativeRelCommutant N M ∧ finrank ℂ (relCommutant N M) = m ∧
        ¬ IsIrreducibleSubfactor N M ∧
        (IsMaximalSubfactor N M ↔ Nat.Prime m) ∧
        (¬ Nat.Prime m → ∃ Pfam : Ico (0 : ℝ) pi → VonNeumannAlgebra H,
          Injective Pfam ∧ ∀ θ, N < Pfam θ ∧ Pfam θ < M ∧ IsII1Factor (Pfam θ) τ)) ∧
    (∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
        (N' M' : VonNeumannAlgebra H') (τ' : (H' →L[ℂ] H') → ℂ),
        IsII1Factor M' τ' ∧ IsII1Factor N' τ' ∧ N' ≤ M' ∧ HasFinitePimsnerPopaIndex N' M' τ' ∧
        IsCommutativeRelCommutant N' M' ∧ finrank ℂ (relCommutant N' M') = m ∧
        ¬ IsMaximalSubfactor N' M' ∧
        ∃ Pfam : Ico (0 : ℝ) pi → VonNeumannAlgebra H',
          Injective Pfam ∧
          ∀ θ, N' < Pfam θ ∧ Pfam θ < M' ∧ IsII1Factor (Pfam θ) τ') := by
  sorry

theorem diagonal_two_biIndecomposable_iff {G : Type u} [Group G] (g : Fin 2 → G)
    (hne : g 0 ≠ g 1) :
    IsBiIndecomposable g ↔ ((g 0)⁻¹ * g 1) ^ 2 ≠ 1 := by
  sorry

theorem diagonal_prime_biIndecomposable_iff {G : Type u} [Group G] {p : ℕ} (hp : Nat.Prime p)
    (g : Fin p → G) (hinj : Injective g) :
    (IsBiIndecomposable g ↔
      ¬ ∃ (F : Subgroup G) (hF : Fintype F) (k₀ : G),
          @card F hF = p ∧ Set.range g = (fun f : F => k₀ * f.1) '' Set.univ) ∧
    ((∀ x : G, x ≠ 1 → x ^ p ≠ 1) → IsBiIndecomposable g) := by
  sorry

def IsAsymmetricSidon {G : Type u} [Group G] {n : ℕ} (g : Fin n → G) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Fin n, (g a₁)⁻¹ * g a₂ = (g b₁)⁻¹ * g b₂ → a₁ = a₂ ∨ a₁ = b₁

theorem biIndecomposable_of_asymmetricSidon {G : Type u} [Group G] {n : ℕ} (hn : 1 ≤ n)
    {g : Fin n → G} (hsid : IsAsymmetricSidon g) : IsBiIndecomposable g := by
  sorry

theorem composite_and_small_group_phenomena :
    IsBiIndecomposable (fun i : Fin 4 =>
      Multiplicative.ofAdd (![(0 : ℤ), 1, 2, 4] i)) ∧
    ¬ IsBiIndecomposable (fun i : Fin 4 =>
      Multiplicative.ofAdd (![(0 : ℤ), 1, 2, 3] i)) ∧
    IsBiIndecomposable (fun i : Fin 3 =>
      Multiplicative.ofAdd (![(0 : ZMod 4), 1, 2] i)) ∧
    IsBiIndecomposable (![(1 : Perm (Fin 3)),
      swap 0 1, swap 0 2] : Fin 3 → Perm (Fin 3)) ∧
    (∀ (p : ℕ), Nat.Prime p → 5 ≤ p →
      ∀ g : Fin (p - 1) → Multiplicative (ZMod p), Injective g →
        ¬ IsBiIndecomposable g) := by
  sorry

theorem infinite_family_maximal_nonirreducible_subfactors (n : ℕ) (hn : 3 ≤ n) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ),
      IsII1Factor M τ ∧
      IsII1Factor N τ ∧
      N ≤ M ∧
      HasFinitePimsnerPopaIndex N M τ ∧
      IsMaximalSubfactor N M ∧
      ¬ IsIrreducibleSubfactor N M ∧
      IsCommutativeRelCommutant N M ∧
      finrank ℂ (relCommutant N M) = n := by
  sorry

theorem mathoverflow_350820 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ),
      IsII1Factor M τ ∧
      IsII1Factor N τ ∧
      N ≤ M ∧
      HasFinitePimsnerPopaIndex N M τ ∧
      IsMaximalSubfactor N M ∧
      IsCommutativeRelCommutant N M ∧
      2 < finrank ℂ (relCommutant N M) := by
  sorry

end Mathoverflow350820

end
