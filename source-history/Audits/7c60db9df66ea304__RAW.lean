import CannasHarness.Chapter18ActualNativeCotangentClockGluing

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch18ActualCotangentLift
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E →L[ℝ] ℝ)
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IC

/-- The smooth map on the original time/cotangent open union is not
supplied. Its literal genuine inverse-slice patch formula is checked
for every chart on the exact covered source. -/
theorem raw_exists_genuine_fitted_inverse_slice_clock (A : ActualNativeBaseClockAtlas E M) :
    ∃ K : nativeCotangentCoveredClock A → CR,
      ContMDiff IS IC ∞ K ∧
      (∀ w, (K w).proj = A.physical (w.val.1,w.val.2.proj)) ∧
      ∀ (a : M) (w : nativeCotangentCoveredClock A),
        w.val.2.proj ∈ (chartAt E a).source →
        (w.val.1,chartAt E a w.val.2.proj) ∈ A.source a →
        A.physical (w.val.1,w.val.2.proj) ∈ (chartAt E a).source →
        let t := w.val.1
        let q := cotExtChart a w.val.2
        K w = (cotExtChart a).symm (A.forward a (t,q.1),
          q.2.comp (fderiv ℝ (fun y : E => A.backward a (t,y)) (A.forward a (t,q.1)))) := by
  refine ⟨nativeCotangentFittedClock A,nativeCotangentFittedClock_smooth A,
    nativeCotangentFittedClock_actual_base A,?_⟩
  intro a w ha ht hf
  have hu : (w : ℝ × CR) ∈ nativeClockChartDomain A a := ⟨ha,ht,hf⟩
  have hc := nativeCotangentFittedClock_on_every_chart A a w hu
  dsimp only
  rw [hc]
  change (cotExtChart a).symm
    (liftedCotangentClock (A.forward a) (A.backward a) (cotExtChart a w.val.2) w.val.1) = _
  have hbase : (cotExtChart a w.val.2).1 = chartAt E a w.val.2.proj :=
    congrArg Prod.fst ((cotExt_apply a w.val.2).trans (cotChart_explicit a w.val.2 ha))
  have hmark : (w.val.1,(cotExtChart a w.val.2).1) ∈ A.source a := by rwa [hbase]
  rw [actual_lift_eq_literal_inverse_slice (A.base_clock a) hmark]

theorem raw_entire_native_zero_section_actual_identity (A : ActualNativeBaseClockAtlas E M)
    (h₀ : ∀ m : M, A.physical (0,m) = m)
    (hMark : ∀ a m : M, m ∈ (chartAt E a).source → (0,chartAt E a m) ∈ A.source a)
    (z : CR) :
    ∃ u : nativeCotangentCoveredClock A,
      (u : ℝ × CR) = (0,z) ∧ nativeCotangentFittedClock A u = z :=
  ⟨⟨(0,z),nativeCotangentCoveredClock_contains_zero A h₀ hMark z⟩,rfl,
    nativeCotangentFittedClock_identity_at_zero A h₀ hMark z⟩

#print axioms raw_exists_genuine_fitted_inverse_slice_clock
#print axioms raw_entire_native_zero_section_actual_identity
