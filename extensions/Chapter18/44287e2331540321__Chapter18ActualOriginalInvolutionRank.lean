import CannasHarness.Chapter18ActualOriginalPoissonLeibniz
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The isotropic span and maximal number of independent involutive
integrals, on the actual tangent of the original system (§18.4). -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

noncomputable section
open scoped Manifold
open ContinuousAlternatingMap
open CannasHarness.Ch18OriginalPoissonLeibniz

namespace CannasHarness.Ch18OriginalInvolutionRank

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

private abbrev oneAsCLM :
    (E [⋀^Fin 1]→L[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm.toLinearEquiv

/-- Positive left contraction of the actual tensor, read in the
algebraic dual of the same finite-dimensional tangent space. -/
private def pointLeftDual (W : NativeTwoForm E M) (p : M) : E →ₗ[ℝ] Module.Dual ℝ E := by
  let C : Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  exact C.symm.toLinearMap.comp (oneAsCLM.toLinearMap.comp
    (show E [⋀^Fin 2]→L[ℝ] ℝ from W p).curryLeft.toLinearMap)

private theorem pointLeftDual_eval (W : NativeTwoForm E M) (p : M) (u v : E) :
    pointLeftDual W p u v = twoFormValue W p u v := by
  let b : E [⋀^Fin 2]→L[ℝ] ℝ := W p
  change b.curryLeft u (fun _ : Fin 1 => v) = b ![u,v]
  have he : (fun _ : Fin 1 => v) = ![v] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  exact congrArg (fun g : Fin 1 → E => b.curryLeft u g) he

private theorem pointLeftDual_injective (W : NativeTwoForm E M) (hW : NativeNondegenerate W)
    (p : M) : Function.Injective (pointLeftDual W p) := by
  intro x y hxy
  have hz : pointLeftDual W p (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  apply sub_eq_zero.mp
  apply hW p (x-y)
  intro v
  rw [← pointLeftDual_eval, hz]
  rfl

/-- The span, in the model carried by the native tangent at p, of all
the genuine fields obtained from the actual differentials at p. -/
def involutionSpan (W : NativeTwoForm E M) (hW : NativeNondegenerate W)
    (f : ι → M → ℝ) (p : M) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i => (nativeHamiltonVector W hW (f i) p : E))

private theorem involutionSpan_le_annihilator_pullback (W : NativeTwoForm E M)
    (hW : NativeNondegenerate W) (f : ι → M → ℝ) (p : M)
    (hCommute : ∀ i j, nativePoisson W hW (f i) (f j) p = 0) :
    involutionSpan W hW f p ≤ (involutionSpan W hW f p).dualAnnihilator.comap
      (pointLeftDual W p) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change pointLeftDual W p (nativeHamiltonVector W hW (f i) p) ∈
    (involutionSpan W hW f p).dualAnnihilator
  apply (Submodule.mem_dualAnnihilator _).mpr
  let L := pointLeftDual W p (nativeHamiltonVector W hW (f i) p)
  have hKer : involutionSpan W hW f p ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (pointLeftDual_eval W p _ _).trans (hCommute i j)
  exact fun v hv => LinearMap.mem_ker.mp (hKer hv)

/-- Every pair of actual tangent vectors in the generated subspace
pairs to zero, not just the chosen generators. -/
theorem actual_original_involution_span_isotropic (W : NativeTwoForm E M)
    (hW : NativeNondegenerate W) (f : ι → M → ℝ) (p : M)
    (hCommute : ∀ i j, nativePoisson W hW (f i) (f j) p = 0)
    (u v : E) (hu : u ∈ involutionSpan W hW f p) (hv : v ∈ involutionSpan W hW f p) :
    twoFormValue W p u v = 0 := by
  have hA : pointLeftDual W p u ∈ (involutionSpan W hW f p).dualAnnihilator :=
    involutionSpan_le_annihilator_pullback W hW f p hCommute hu
  rw [← pointLeftDual_eval]
  exact (Submodule.mem_dualAnnihilator _).mp hA v hv

/-- The derived pointwise rank bound still holds where the differentials
become dependent, and does not require a preselected half-sized family. -/
theorem actual_original_involution_span_double_rank_le (W : NativeTwoForm E M)
    (hW : NativeNondegenerate W) (f : ι → M → ℝ) (p : M)
    (hCommute : ∀ i j, nativePoisson W hW (f i) (f j) p = 0) :
    2 * Module.finrank ℝ (involutionSpan W hW f p) ≤ Module.finrank ℝ E := by
  let S := involutionSpan W hW f p
  let J : S →ₗ[ℝ] S.dualAnnihilator :=
    ((pointLeftDual W p).comp S.subtype).codRestrict S.dualAnnihilator
      (fun u => involutionSpan_le_annihilator_pullback W hW f p hCommute u.property)
  have hJ : Function.Injective J := by
    intro u v h
    apply Subtype.ext
    apply pointLeftDual_injective W hW p
    exact congrArg (fun a : S.dualAnnihilator => a.val) h
  have hFin := LinearMap.finrank_le_finrank_of_injective hJ
  change 2 * Module.finrank ℝ S ≤ Module.finrank ℝ E
  rw [two_mul, ← Subspace.finrank_add_finrank_dualAnnihilator_eq S]
  exact Nat.add_le_add_left hFin _

/-- Independence is transported using the literal equation
ω(X_f,-)=df, not assumed for a substitute set of tangent directions. -/
theorem actual_original_involution_span_card_rank [Fintype ι] (W : NativeTwoForm E M)
    (hW : NativeNondegenerate W) (f : ι → M → ℝ) (p : M)
    (hInd : LinearIndependent ℝ fun i =>
      (show E →L[ℝ] ℝ from mfderiv IE IR (f i) p).toLinearMap) :
    Module.finrank ℝ (involutionSpan W hW f p) = Fintype.card ι := by
  let X : ι → E := fun i => nativeHamiltonVector W hW (f i) p
  have hEq : pointLeftDual W p ∘ X = fun i =>
      (show E →L[ℝ] ℝ from mfderiv IE IR (f i) p).toLinearMap := by
    funext i
    ext v
    exact (pointLeftDual_eval W p (X i) v).trans (nativeHamiltonVector_contract W hW (f i) p v)
  have hComp : LinearIndependent ℝ (pointLeftDual W p ∘ X) := by
    rw [hEq]
    exact hInd
  exact finrank_span_eq_card (LinearIndependent.of_comp _ hComp)

theorem actual_original_involution_card_le_half_at [Fintype ι] (W : NativeTwoForm E M)
    (hW : NativeNondegenerate W) (f : ι → M → ℝ) (p : M)
    (hCommute : ∀ i j, nativePoisson W hW (f i) (f j) p = 0)
    (hInd : LinearIndependent ℝ fun i =>
      (show E →L[ℝ] ℝ from mfderiv IE IR (f i) p).toLinearMap) :
    2 * Fintype.card ι ≤ Module.finrank ℝ E ∧ Fintype.card ι ≤ Module.finrank ℝ E / 2 := by
  have hd := actual_original_involution_span_double_rank_le W hW f p hCommute
  rw [actual_original_involution_span_card_rank W hW f p hInd] at hd
  exact ⟨hd,(Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm] using hd)⟩

/-- The book's independence on an open dense subset of a nonempty
phase space implies the advertised half-dimension upper bound. -/
theorem actual_original_involution_card_le_half [Fintype ι] [Nonempty M] (W : NativeTwoForm E M)
    (hW : NativeNondegenerate W) (f : ι → M → ℝ)
    (hCommute : ∀ i j p, nativePoisson W hW (f i) (f j) p = 0)
    {U : Set M} (_hOpen : IsOpen U) (hDense : Dense U)
    (hInd : ∀ p ∈ U, LinearIndependent ℝ fun i =>
      (show E →L[ℝ] ℝ from mfderiv IE IR (f i) p).toLinearMap) :
    Fintype.card ι ≤ Module.finrank ℝ E / 2 := by
  obtain ⟨p,hp⟩ := hDense.nonempty
  exact (actual_original_involution_card_le_half_at W hW f p
    (fun i j => hCommute i j p) (hInd p hp)).2

#print axioms actual_original_involution_span_isotropic
#print axioms actual_original_involution_span_double_rank_le
#print axioms actual_original_involution_span_card_rank
#print axioms actual_original_involution_card_le_half_at
#print axioms actual_original_involution_card_le_half

end CannasHarness.Ch18OriginalInvolutionRank
