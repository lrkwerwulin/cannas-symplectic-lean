import CannasHarness.Chapter18ActualCompactBandRealPhaseCover

/-! Smooth descent along the true standard phase cover on an actual
open value window. Forward smoothness uses a true local angle branch;
backward smoothness uses a local inverse of the true lifted map.
The range is proved open, not supplied as a hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice CannasHarness.Chapter29StandardCircleProductManifold
variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n→ℝ) × (Fin n→ℝ))
local notation "T" => (NativePeriodTorusProduct n n)
local notation "IT" => (nativePeriodTorusModel n n)

/-- Descend the genuine normalized real angles, with their exact
integer relation, to the smooth standard product on the given open band. -/
theorem actualStandardPeriodPhaseCover_smooth_descent
    (G : Y×Y→M) {U : Set Y} (hU : IsOpen U)
    (hLoc : ∀ x : Y×Y, x.1∈U → IsLocalDiffeomorphAt IYY IM ∞ G x)
    (hRel : ∀ x y : Y×Y, x.1∈U → y.1∈U →
      (G x=G y ↔ actualStandardPeriodPhaseCover x=actualStandardPeriodPhaseCover y)) :
    letI := standardCircleProductChartedSpace (Fin n)
    ∃ e : PartialDiffeomorph IT IM T M ∞,
      e.source=Prod.fst⁻¹' U ∧ e.target=G '' (Prod.fst⁻¹' U) ∧
      ∀ x : Y×Y, x.1∈U → e (actualStandardPeriodPhaseCover x)=G x := by
  classical
  letI := standardCircleProductChartedSpace (Fin n)
  let P : (Y×Y)→T := actualStandardPeriodPhaseCover
  let W : Set (Y×Y) := Prod.fst⁻¹' U
  let Q : Set T := Prod.fst⁻¹' U
  let V : Set M := G '' W
  have hW : IsOpen W := hU.preimage continuous_fst
  have hQ : IsOpen Q := hU.preimage continuous_fst
  let s : T→(Y×Y) := fun z => (actualStandardPeriodPhaseCover_surjective z).choose
  have hs : RightInverse s P := fun z => (actualStandardPeriodPhaseCover_surjective z).choose_spec
  have hB {a : T→(Y×Y)} (ha : RightInverse a P) (z : T) : (a z).1=z.1 :=
    (actualStandardPeriodPhaseCover_fst (a z)).symm.trans (congrArg Prod.fst (ha z))
  let f : T→M := G ∘ s
  let g : M→T := fun y => if hy : y∈V then P hy.choose else P 0
  have hFG (x : Y×Y) (hx : x∈W) : f (P x)=G x := by
    have h₀ : (s (P x)).1∈U := by rw [hB hs]; exact hx
    exact (hRel (s (P x)) x h₀ hx).mpr (hs (P x))
  have hGP (x : Y×Y) (hx : x∈W) : g (G x)=P x := by
    have h : G x∈V := ⟨x,hx,rfl⟩
    change (if hy : G x∈V then P hy.choose else P 0)=P x
    rw [dif_pos h]
    exact (hRel h.choose x h.choose_spec.1 hx).mp h.choose_spec.2
  have hInvNear (x : Y×Y) (hx : x∈W) :
      ∀ᶠ y in 𝓝 (G x), (hLoc x hx).localInverse y∈W ∧
        G ((hLoc x hx).localInverse y)=y := by
    let h := hLoc x hx
    have hEq : h.localInverse (G x)=x := h.localInverse_left_inv h.localInverse_mem_target
    have hS : W∈𝓝 (h.localInverse (G x)) := by rw [hEq]; exact hW.mem_nhds hx
    have hu := h.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds hS
    filter_upwards [hu,h.localInverse_eventuallyEq_right] with y hy he
    exact ⟨hy,he⟩
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    filter_upwards [hInvNear x hx] with y hy
    exact ⟨(hLoc x hx).localInverse y,hy.1,hy.2⟩
  have hf : ContMDiffOn IT IM ∞ f Q := by
    intro z hz
    obtain ⟨a,ha,hav⟩ := actualStandardPeriodPhaseCover_smooth_rightInverseAt z
    have haW : a z∈W := by change (a z).1∈U; rw [hB hav]; exact hz
    have h0 := (hLoc (a z) haW).contMDiffAt.comp z ha
    have he : f =ᶠ[𝓝 z] G ∘ a := by
      filter_upwards [hQ.mem_nhds hz] with w hw
      have hsW : (s w).1∈U := by rw [hB hs]; exact hw
      have haW' : (a w).1∈U := by rw [hB hav]; exact hw
      exact (hRel (s w) (a w) hsW haW').mpr ((hs w).trans (hav w).symm)
    exact (h0.congr_of_eventuallyEq he).contMDiffWithinAt
  have hg : ContMDiffOn IM IT ∞ g V := by
    rintro _ ⟨x,hx,rfl⟩
    let h := hLoc x hx
    have h0 := actualStandardPeriodPhaseCover_contMDiff.contMDiffAt.comp (G x) h.localInverse_contMDiffAt
    have he : g =ᶠ[𝓝 (G x)] P ∘ h.localInverse := by
      filter_upwards [hInvNear x hx] with y hy
      have hq := hGP (h.localInverse y) hy.1
      rw [show G (h.localInverse y)=y from hy.2] at hq
      exact hq
    exact (h0.congr_of_eventuallyEq he).contMDiffWithinAt
  let e : PartialDiffeomorph IT IM T M ∞ :=
    { toPartialEquiv :=
        { toFun := f
          invFun := g
          source := Q
          target := V
          map_source' := by
            intro z hz
            have hzW : s z∈W := by change (s z).1∈U; rw [hB hs]; exact hz
            exact ⟨s z,hzW,rfl⟩
          map_target' := by
            rintro _ ⟨x,hx,rfl⟩
            change (g (G x)).1∈U
            rw [hGP x hx,actualStandardPeriodPhaseCover_fst]
            exact hx
          left_inv' := by
            intro z hz
            have hzW : s z∈W := by change (s z).1∈U; rw [hB hs]; exact hz
            change g (G (s z))=z
            rw [hGP (s z) hzW,hs]
          right_inv' := by
            rintro _ ⟨x,hx,rfl⟩
            rw [hGP x hx,hFG x hx] }
      open_source := hQ
      open_target := hV
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := hg }
  exact ⟨e,rfl,rfl,hFG⟩

#print axioms actualStandardPeriodPhaseCover_smooth_descent
end CannasHarness.Smooth.Ch18JointRegular
