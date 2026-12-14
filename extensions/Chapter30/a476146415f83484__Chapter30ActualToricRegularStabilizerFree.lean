import CannasHarness.Chapter30ActualToricRegularOrbitNativeShear
import CannasHarness.Chapter30ActualRegularCompactOrbitStabilizerFinite
import CannasHarness.Chapter30ActualFiniteCyclicFixedChart
import CannasHarness.Chapter30ActualGlobalActionKernel
import Mathlib.GroupTheory.OrderOfElement

/-! Close freeness at the literal original regular toric point
by actual finite stabilizer, native square-zero shear and the
already validated finite cyclic Bochner first-jet propagation.
An ineffective global kernel is not discarded. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ToricRegularFreeness
open Ch30ActualRegularStabilizerFinite Ch30FiniteCyclicNull Ch30ActualAffineSupport Ch30FiniteStabilizerChart
open CannasHarness.Chapter29StandardCircleProductManifold

section FiniteShear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Over the real numbers a positive finite iterate cannot
annihilate a nonzero square-zero shear. -/
theorem actual_real_finite_iterate_shear_eq_identity
    (A : E→L[ℝ]E) (hS : ∀ v : E,A (A v-v)=A v-v)
    (m : ℕ) (hm : 0<m) (hP : (A : E→E)^[m]=id) :
    A=ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext
  intro v
  let u := A v-v
  have hU : A u=u := hS v
  have hV : A v=v+u := by dsimp [u]; abel
  have hI (k : ℕ) : (A : E→E)^[k] v=v+(k:ℝ)•u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,map_add,map_smul,hU,Nat.cast_succ,add_smul,one_smul,hV]
      abel
  have h0 : v+(m:ℝ)•u=v := (hI m).symm.trans (congrFun hP v)
  have hz : (m:ℝ)•u=0 := add_left_cancel (h0.trans (add_zero v).symm)
  have hmr : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hu : u=0 := (smul_eq_zero.mp hz).resolve_left hmr.ne'
  exact sub_eq_zero.mp hu

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- At a literal fixed point, all actual native derivatives of
the smooth iterates are iterates of the original native derivative. -/
theorem actual_fixed_point_native_derivative_iterate
    (s : M→M) (hs : ContMDiff IE IE ∞ s) (p : M) (hp : s p=p) (m : ℕ) :
    ((mfderiv IE IE (s^[m]) p : E→L[ℝ]E) : E→E) =
      ((mfderiv IE IE s p : E→L[ℝ]E) : E→E)^[m] := by
  induction m with
  | zero =>
    funext v
    change (mfderiv IE IE (id : M→M) p : E→L[ℝ]E) v=v
    rw [mfderiv_id]; rfl
  | succ m ih =>
    have hI := hs.iterate m
    have hSp : (s^[m]) p=p := Function.iterate_fixed hp m
    have hEq : s^[m+1]=s ∘ s^[m] := Function.iterate_succ' s m
    funext v
    rw [hEq,mfderiv_comp p
      (hs.mdifferentiableAt (by simp)) (hI.mdifferentiableAt (by simp)),hSp]
    change (mfderiv IE IE s p : E→L[ℝ]E) ((mfderiv IE IE (s^[m]) p : E→L[ℝ]E) v)=_
    rw [congrFun ih v,Function.iterate_succ_apply']
end FiniteShear

section Original
variable {I M : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (RealCoordinates (2*n)) M] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "DD" => CircleProductModel I
local notation "GG" => (I→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "ER" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ER)
local notation "IM" => 𝓘(ℝ,TD)
local instance stockRegularFreeAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ) (p : M)

include hμ in
/-- Every true stabilizer element at a regular toric point fixes
the whole connected original source. The identity jet is derived,
not hypothesized, and no symplectic-quotient geometry is supplied. -/
theorem actual_toric_regular_original_stabilizer_fixes_all
    (hn : Fintype.card I=n) (hR : Surjective (mfderiv IE IM μ p : ER→L[ℝ]TD))
    (g : GG) (hg : g∈ψ.stabilizer p) (y : M) :
    ψ.action g y=y := by
  letI : IsManifold 𝓘(ℝ,DD) ∞ GG := standardCircleProductIsManifold I
  let H := ψ.stabilizer p
  letI : Finite H := actual_original_regular_stabilizer_is_finite μ hμ p hR
  let a : H := ⟨g,hg⟩
  obtain ⟨m,hm,hPow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite a)
  have hP : g^m=1 := congrArg (Subtype.val : H→GG) hPow
  let s : M→M := ψ.action g
  have hs : ContMDiff IE IE ∞ s := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hp : s p=p := hg
  letI := actualBookRegularAction ψ
  have hPeriod : s^[m]=id := by
    funext z
    change (g • · : M→M)^[m] z=z
    rw [smul_iterate_apply,hP,one_smul]
  let A : ER→L[ℝ]ER := mfderiv IE IE s p
  have hEventually : (s^[m]) =ᶠ[𝓝 p] (id : M→M) :=
    Filter.Eventually.of_forall (congrFun hPeriod)
  have hPeriodD : (mfderiv IE IE (s^[m]) p : ER→L[ℝ]ER)=
      (mfderiv IE IE (id : M→M) p : ER→L[ℝ]ER) :=
    hEventually.mfderiv_eq (I:=IE) (I':=IE)
  have hAP : (A : ER→ER)^[m]=id := by
    calc
      _ = ((mfderiv IE IE (s^[m]) p : ER→L[ℝ]ER) : ER→ER) :=
        (actual_fixed_point_native_derivative_iterate s hs p hp m).symm
      _ = id := by
        funext v
        change (mfderiv IE IE (s^[m]) p : ER→L[ℝ]ER) v=v
        rw [hPeriodD,mfderiv_id]; rfl
  have hSh : ∀ v : ER,A (A v-v)=A v-v :=
    actual_toric_regular_original_stabilizer_native_shear μ hμ p hn hR g hp
  have hA : A=ContinuousLinearMap.id ℝ ER := actual_real_finite_iterate_shear_eq_identity A hSh m hm hAP
  change s y=y
  by_contra hy
  have hf := actual_nontrivial_finite_cyclic_fixed_chart_nonidentity_fderiv s hs m hm hPeriod ⟨y,hy⟩ p hp
  apply hf
  rw [actual_finite_cyclic_chart_center_fderiv s hs p hp]
  exact hA

include hμ in
/-- The true isotropy can be exactly the ineffective kernel,
not necessarily trivial, in the original non-effective action. -/
theorem actual_toric_regular_original_stabilizer_eq_global_kernel
    (hn : Fintype.card I=n) (hR : Surjective (mfderiv IE IM μ p : ER→L[ℝ]TD)) :
    ψ.stabilizer p=actualGlobalSmoothActionKernel ψ := by
  apply le_antisymm
  · intro g hg
    exact (actual_mem_global_smooth_action_kernel ψ g).mpr
      (actual_toric_regular_original_stabilizer_fixes_all μ hμ p hn hR g hg)
  · intro g hg
    exact (actual_mem_global_smooth_action_kernel ψ g).mp hg p

include hμ in
/-- Reproducible removal of the regular-freeness hypothesis in
the effective toric scope, without claiming a whole level is one orbit. -/
theorem actual_toric_effective_regular_original_stabilizer_eq_bot
    (hn : Fintype.card I=n) (hR : Surjective (mfderiv IE IM μ p : ER→L[ℝ]TD))
    (hEff : ∀ g : GG,(∀ y : M,ψ.action g y=y)→g=1) :
    ψ.stabilizer p=⊥ := by
  rw [actual_toric_regular_original_stabilizer_eq_global_kernel μ hμ p hn hR]
  apply le_antisymm _ bot_le
  intro g hg
  exact Subgroup.mem_bot.mpr (hEff g ((actual_mem_global_smooth_action_kernel ψ g).mp hg))

end Original

#print axioms actual_real_finite_iterate_shear_eq_identity
#print axioms actual_fixed_point_native_derivative_iterate
#print axioms actual_toric_regular_original_stabilizer_fixes_all
#print axioms actual_toric_regular_original_stabilizer_eq_global_kernel
#print axioms actual_toric_effective_regular_original_stabilizer_eq_bot
end CannasHarness.Smooth.Ch30ToricRegularFreeness
