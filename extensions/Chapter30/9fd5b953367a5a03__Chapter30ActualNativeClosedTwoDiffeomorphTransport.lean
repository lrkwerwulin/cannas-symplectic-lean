import CannasHarness.Chapter30ActualTransportedReducedTwoClosed

/-! Pullback regularity in the exact native chart criterion from
the accepted reduction. The derivative comparison uses the true
inverse chart on its domain. Nondegeneracy uses the actual inverse
diffeomorphism jet, not a dimension or chart-identity assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1750000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Filter Topology
open scoped ContDiff Manifold

variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
local notation "IX" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,F)

section CoordinateRegularity
variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]

/-- The exact native pullback of a smooth closed two-tensor is
smooth and closed in the source's genuine charts. The formula is
proved on each full open chart target, prior to differentiation. -/
theorem book_actual_native_two_pullback_smooth_closed
    (f : X → Y) (hf : ContMDiff IX IY ∞ f)
    (Ω : BookNativeTwoForm F Y) (hΩs : BookNativeTwoSmoothInCharts Ω)
    (hΩd : BookNativeTwoClosedInCharts Ω) :
    let B := bookNativeTwoPullback (E:=E) (F:=F) f Ω
    BookNativeTwoSmoothInCharts B ∧ BookNativeTwoClosedInCharts B := by
  let B := bookNativeTwoPullback (E:=E) (F:=F) f Ω
  have hLoc (b : X) (x : E) (hx : x ∈ (chartAt E b).target) :
      ContDiffAt ℝ ∞ (bookActualNativeTwoInChart B b) x ∧
        bookActualRealTwoExterior (bookActualNativeTwoInChart B b) x = 0 := by
    let c := chartAt E b
    let k : E → X := c.symm
    let g := f ∘ k
    have hk (z : E) (hz : z ∈ c.target) : ContMDiffAt IX IX ∞ k z :=
      (contMDiffOn_chart_symm (I:=IX) (n:=∞) (x:=b)).contMDiffAt (c.open_target.mem_nhds hz)
    have hg : ContMDiffOn IX IY ∞ g c.target := fun z hz =>
      ((hf (k z)).comp z (hk z hz)).contMDiffWithinAt
    have hEq : (bookActualNativeTwoInChart B b) =ᶠ[𝓝 x]
        bookNativeTwoPullback (E:=E) (F:=F) g Ω := by
      filter_upwards [c.open_target.mem_nhds hx] with z hz
      exact (book_actual_native_two_pullback_comp_at k f Ω z
        ((hk z hz).mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))).symm
    have hS := book_actual_native_two_model_pullback_smooth_at Ω hΩs g c.target c.open_target hg x hx
    refine ⟨hS.congr_of_eventuallyEq hEq,?_⟩
    have hh := book_actual_native_two_model_pullback_closed_at Ω hΩs hΩd g c.target c.open_target hg x hx
    unfold bookActualRealTwoExterior at hh ⊢
    rw [hEq.fderiv_eq]
    exact hh
  exact ⟨fun b x hx => (hLoc b x hx).1.contDiffWithinAt,fun b x hx => (hLoc b x hx).2⟩

end CoordinateRegularity

/-- The inverse derivative of the *actual* diffeomorphism witnesses
nondegeneracy of the native pullback on the original source atlas. -/
theorem book_actual_native_two_diffeomorph_pullback_nondegenerate
    (d : Diffeomorph IX IY X Y ∞) (Ω : BookNativeTwoForm F Y)
    (hΩ : ∀ (y : Y) (v : F), (∀ w : F, Ω y ![v,w] = 0) → v = 0) :
    ∀ (x : X) (v : E), (∀ w : E, bookNativeTwoPullback (E:=E) (F:=F) d Ω x ![v,w] = 0) → v = 0 := by
  intro x v hv
  let L : E →L[ℝ] F := mfderiv IX IY (d : X → Y) x
  let R : F →L[ℝ] E := mfderiv IY IX (d.symm : Y → X) (d x)
  have hd := d.mdifferentiable (by simp)
  have hi := d.symm.mdifferentiable (by simp)
  have hRL : R.comp L = ContinuousLinearMap.id ℝ E := by
    have h := mfderiv_comp (I:=IX) (I':=IY) (I'':=IX) x (hi (d x)) (hd x)
    have hEq : (d.symm : Y → X) ∘ (d : X → Y) = id := funext d.symm_apply_apply
    rw [hEq,mfderiv_id] at h
    exact h.symm
  have hLR : L.comp R = ContinuousLinearMap.id ℝ F := by
    have h := mfderiv_comp (I:=IY) (I':=IX) (I'':=IY) (d x) (hd (d.symm (d x))) (hi (d x))
    have hEq : (d : X → Y) ∘ (d.symm : Y → X) = id := funext d.apply_symm_apply
    rw [hEq,mfderiv_id,d.symm_apply_apply] at h
    exact h.symm
  have h₀ : L v = 0 := hΩ (d x) (L v) fun w => by
    have hw := hv (R w)
    have hJ : L (R w) = w := DFunLike.congr_fun hLR w
    change (Ω (d x)).compContinuousLinearMap L ![v,R w] = 0 at hw
    rw [book_actual_two_tensor_comp_pair,hJ] at hw
    exact hw
  calc
    v = R (L v) := (DFunLike.congr_fun hRL v).symm
    _ = 0 := by rw [h₀,map_zero]

end Cannas.ActualBookNearbyFree
