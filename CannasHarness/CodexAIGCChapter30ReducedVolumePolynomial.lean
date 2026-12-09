import CannasHarness.CodexAIGCCircleReduction
import CannasHarness.CodexAIGCUnnumbered17TopFormLinearity
import Mathlib.Algebra.Polynomial.BigOperators

/-! Cannas da Silva, §30.3, PDF p. 203, b003–005.
The polynomial is a genuine normalized integral of a native wedge power,
not an arbitrary candidate for the Duistermaat–Heckman pushforward.
-/

set_option autoImplicit false
noncomputable section

open scoped Manifold ContDiff BigOperators
open Set MeasureTheory Module

namespace CannasHarness.Smooth.Ch30ReducedVolume
open Ch17HodgeCovector Ch17IntegratedAdjoint Ch17TopFormLinearity

private theorem bilinear_mul_affine_finite_sum
    {X Y V : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup V] [Module ℝ V]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] V) (a : ℕ → X) (u v : Y) (m : ℕ) :
    ∃ c : ℕ → V, ∀ x : ℝ,
      B (∑ i ∈ Finset.range (m + 1), x ^ i • a i) (u - x • v) =
        ∑ i ∈ Finset.range (m + 2), x ^ i • c i := by
  classical
  let aa : ℕ → V := fun i => if i < m + 1 then B (a i) u else 0
  let bb : ℕ → V := fun i => if i = 0 then 0 else B (a (i - 1)) v
  refine ⟨fun i => aa i - bb i, fun x => ?_⟩
  have ha : (∑ i ∈ Finset.range (m + 2), x ^ i • aa i) =
      ∑ i ∈ Finset.range (m + 1), x ^ i • B (a i) u := by
    rw [Finset.sum_range_succ]
    simp only [aa, lt_irrefl, if_false, smul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [if_pos (Finset.mem_range.mp hi)]
  have hb : (∑ i ∈ Finset.range (m + 2), x ^ i • bb i) =
      x • ∑ i ∈ Finset.range (m + 1), x ^ i • B (a i) v := by
    rw [Finset.sum_range_succ', Finset.smul_sum]
    simp only [bb, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, smul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, pow_succ']
  simp only [smul_sub, Finset.sum_sub_distrib, ha, hb, map_sub, map_smul]
  rw [map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {d k l : ℕ}

/-- Native smooth wedge, as a bilinear map, with the genuine signed
shuffle operation as its underlying function. -/
def smoothWedge (b : Basis (Fin d) ℝ E) :
    SmoothForms (E := E) (M := M) k →ₗ[ℝ]
      SmoothForms (E := E) (M := M) l →ₗ[ℝ]
      SmoothForms (E := E) (M := M) (k + l) :=
  LinearMap.mk₂ ℝ
    (fun A B => ⟨formWedge b A.1 B.1, formWedge_isSmooth b A.1 B.1 A.2 B.2⟩)
    (by intro A A' B; apply Subtype.ext; funext p; exact map_add ((wedgeCAMCLM b).flip (B.1 p)) (A.1 p) (A'.1 p))
    (by intro x A B; apply Subtype.ext; funext p; exact map_smul ((wedgeCAMCLM b).flip (B.1 p)) x (A.1 p))
    (by intro A B B'; apply Subtype.ext; funext p; exact map_add (wedgeCAMCLM b (A.1 p)) (B.1 p) (B'.1 p))
    (by intro x A B; apply Subtype.ext; funext p; exact map_smul (wedgeCAMCLM b (A.1 p)) x (B.1 p))

/-- The constant unit 0-form, evaluating to 1 on the empty list of vectors. -/
def smoothUnitZeroForm : SmoothForms (E := E) (M := M) 0 := by
  let a : AlternatingFiber E 0 := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  refine ⟨fun _ => a, fun p => ?_⟩
  have hh : Form.inChart (fun _ : M => a) p = fun _ : E => a := by
    funext y
    ext v
    change a _ = a v
    congr 1
  exact hh ▸ contDiffOn_const

/-- Iterated genuine wedge with the degree convention 2m. -/
def smoothTwoFormPower (b : Basis (Fin d) ℝ E)
    (om : SmoothForms (E := E) (M := M) 2) :
    (m : ℕ) → SmoothForms (E := E) (M := M) (2 * m)
  | 0 => smoothUnitZeroForm
  | m + 1 => smoothWedge b (smoothTwoFormPower b om m) om

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem smoothTwoFormPower_affine_coefficients (b : Basis (Fin d) ℝ E)
    (om β : SmoothForms (E := E) (M := M) 2) (m : ℕ) :
    ∃ a : ℕ → SmoothForms (E := E) (M := M) (2 * m),
      ∀ x : ℝ, smoothTwoFormPower b (om - x • β) m =
        ∑ i ∈ Finset.range (m+1), x^i • a i := by
  induction m with
  | zero =>
    exact ⟨fun _ => smoothUnitZeroForm, fun x => by simp [smoothTwoFormPower]⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨c, hc⟩ := bilinear_mul_affine_finite_sum (V := SmoothForms (E := E) (M := M) (2*m+2)) (smoothWedge (M := M) (k := 2*m) (l := 2) b) a om β m
    exact ⟨c, fun x => by rw [smoothTwoFormPower, ha x]; exact hc x⟩

variable [T2Space M] [CompactSpace M] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Normalized volume of the affine family on the fixed reduced manifold;
m is the half-dimension of that manifold, i.e. n−1 in the text. -/
def affineReducedVolume {m : ℕ} (b : Basis (Fin (2*m)) ℝ E)
    (om β : SmoothForms (E := E) (M := M) 2) (x : ℝ) : ℝ :=
  ((m.factorial : ℝ)⁻¹) * compactTopIntegralLinear μ b
    (smoothTwoFormPower b (om - x • β) m)

/-- The literal compact top-form integral of (om − xβ)^m/m! is a
polynomial of degree at most m. No assumption of exact degree or
nonzero leading coefficient is made. -/
theorem affineReducedVolume_polynomial {m : ℕ}
    (b : Basis (Fin (2*m)) ℝ E)
    (om β : SmoothForms (E := E) (M := M) 2) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ m ∧
      ∀ x : ℝ, affineReducedVolume μ b om β x = P.eval x := by
  obtain ⟨a, ha⟩ := smoothTwoFormPower_affine_coefficients b om β m
  let I := compactTopIntegralLinear (M := M) μ b
  let c : ℕ → ℝ := fun i => (m.factorial : ℝ)⁻¹ * I (a i)
  refine ⟨∑ i ∈ Finset.range (m+1), Polynomial.monomial i (c i), ?_, fun x => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (Polynomial.natDegree_monomial_le _).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  · simp only [affineReducedVolume, ha x, map_sum, map_smul, smul_eq_mul,
      Finset.mul_sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, c, I]
    apply Finset.sum_congr rfl
    intro i _
    ring

section ActualReduction

variable {A N L Z G : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace N] [ChartedSpace A N] [IsManifold 𝓘(ℝ, A) ∞ N]
  [TopologicalSpace Z] [ChartedSpace L Z] [IsManifold 𝓘(ℝ, L) ∞ Z]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ, ℝ) ∞ G]
  [CompactSpace G] [ConnectedSpace G]
  {ψ : SmoothAction ℝ G A N} {w : SymplecticForm A N} {moment : N → ℝ}

/-- Actual normalized wedge volume of the reduced two-form in a smooth
presentation of the level, with the chosen oriented coordinates. -/
def circleReducedWedgeVolume {m : ℕ} (b : Basis (Fin (2*m)) ℝ E)
    {x : ℝ} (R : CircleReductionAt ψ w moment x Z M (EZ := L) (EB := E)) : ℝ :=
  ((m.factorial : ℝ)⁻¹) * compactTopIntegralLinear μ b
    (smoothTwoFormPower b ⟨R.reduced.form, R.reduced.isSymplectic.1⟩ m)

omit [LieGroup 𝓘(ℝ, ℝ) ∞ G] [CompactSpace G] [ConnectedSpace G] in
/-- Once the nearby genuine circle reductions are presented on the fixed
reduced manifold and their actual forms are identified by the conclusion
of Proposition 30.7, their normalized wedge volumes obey one degree
bound. This does not prove the reduction identifications or an
integral-transport theorem between different presentations. -/
theorem circleReducedWedgeVolume_polynomial_of_fixedBase {m : ℕ}
    (b : Basis (Fin (2*m)) ℝ E) {ε : ℝ}
    (R₀ : CircleReductionAt ψ w moment 0 Z M (EZ := L) (EB := E))
    (R : ∀ x : Ioo (-ε) ε, CircleReductionAt ψ w moment (x : ℝ) Z M
      (EZ := L) (EB := E))
    (β : SmoothForms (E := E) (M := M) 2)
    (hform : ∀ x : Ioo (-ε) ε, (R x).reduced.form = R₀.reduced.form - (x : ℝ) • β.1) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ m ∧ ∀ x : Ioo (-ε) ε,
      circleReducedWedgeVolume μ b (R x) = P.eval (x : ℝ) := by
  let om : SmoothForms (E := E) (M := M) 2 := ⟨R₀.reduced.form, R₀.reduced.isSymplectic.1⟩
  obtain ⟨P, hP, he⟩ := affineReducedVolume_polynomial μ b om β
  refine ⟨P, hP, fun x => ?_⟩
  have hf : (⟨(R x).reduced.form, (R x).reduced.isSymplectic.1⟩ :
      SmoothForms (E := E) (M := M) 2) = om - (x : ℝ) • β :=
    Subtype.ext (hform x)
  simp only [circleReducedWedgeVolume, hf]
  exact he x

end ActualReduction

#print axioms circleReducedWedgeVolume
#print axioms circleReducedWedgeVolume_polynomial_of_fixedBase
#print axioms smoothWedge
#print axioms smoothUnitZeroForm
#print axioms smoothTwoFormPower_affine_coefficients
#print axioms affineReducedVolume
#print axioms affineReducedVolume_polynomial

end CannasHarness.Smooth.Ch30ReducedVolume
