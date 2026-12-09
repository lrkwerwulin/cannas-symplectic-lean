import CannasHarness.CodexAIGCChapter06CompactFlowUniformization

/-! On a common open signed time rectangle, a genuine smooth local
flow whose true spatial differential preserves the other field
commutes with the other genuine local flow. The intermediate points
are kept in their correct chart flow domains and the comparison is
by the actual native manifold uniqueness theorem. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section
open Set Function Filter Bundle
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch18LocalFlowCommutation

open Ch06CompactFlowUniformization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E))

/-- The common local commutation rectangle carries both accurate
intermediate-neighborhood conditions, so it can subsequently be
identified with any actual supplied complete trajectories. -/
theorem localFlows_commute_of_preserves
    (X Y : (p : M) → TangentSpace IE p) (p : M)
    (hY : ContMDiff IE 𝓘(ℝ,E).tangent 1 (fun x => (⟨x,Y x⟩ : TangentBundle IE M)))
    (F : LocalFlowGerm X p) (G : LocalFlowGerm Y p)
    (hPush : ∀ t ∈ Ioo (-F.radius) F.radius, ∀ x ∈ F.neighborhood,
      mfderiv IE IE (fun q : M => F.timeMap (t,q)) x (Y x) = Y (F.timeMap (t,x))) :
    ∃ r > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      Ioo (-r) r ⊆ Ioo (-F.radius) F.radius ∩ Ioo (-G.radius) G.radius ∧
      U ⊆ F.neighborhood ∩ G.neighborhood ∧
      (∀ x ∈ U, ∀ t ∈ Ioo (-r) r,
        F.timeMap (t,x) ∈ G.neighborhood ∧ G.timeMap (t,x) ∈ F.neighborhood) ∧
      ∀ x ∈ U, ∀ s ∈ Ioo (-r) r, ∀ t ∈ Ioo (-r) r,
        F.timeMap (s,G.timeMap (t,x)) = G.timeMap (t,F.timeMap (s,x)) := by
  let A : Set (ℝ × M) := Ioo (-F.radius) F.radius ×ˢ F.neighborhood
  let B : Set (ℝ × M) := Ioo (-G.radius) G.radius ×ˢ G.neighborhood
  have hA : IsOpen A := isOpen_Ioo.prod F.isOpen_neighborhood
  have hB : IsOpen B := isOpen_Ioo.prod G.isOpen_neighborhood
  have hAp : ((0 : ℝ),p) ∈ A :=
    ⟨⟨neg_lt_zero.mpr F.positive,F.positive⟩,F.mem_neighborhood⟩
  have hBp : ((0 : ℝ),p) ∈ B :=
    ⟨⟨neg_lt_zero.mpr G.positive,G.positive⟩,G.mem_neighborhood⟩
  have hFAt : ContinuousAt F.timeMap (0,p) := (F.smooth.contMDiffAt (hA.mem_nhds hAp)).continuousAt
  have hGAt : ContinuousAt G.timeMap (0,p) := (G.smooth.contMDiffAt (hB.mem_nhds hBp)).continuousAt
  have hnF : F.timeMap ⁻¹' G.neighborhood ∈ 𝓝 ((0 : ℝ),p) :=
    hFAt.preimage_mem_nhds (by rw [F.initial p F.mem_neighborhood]; exact G.isOpen_neighborhood.mem_nhds G.mem_neighborhood)
  have hnG : G.timeMap ⁻¹' F.neighborhood ∈ 𝓝 ((0 : ℝ),p) :=
    hGAt.preimage_mem_nhds (by rw [G.initial p G.mem_neighborhood]; exact F.isOpen_neighborhood.mem_nhds F.mem_neighborhood)
  let Q := (A ∩ B) ∩ (F.timeMap ⁻¹' G.neighborhood ∩ G.timeMap ⁻¹' F.neighborhood)
  have hQ : Q ∈ 𝓝 ((0 : ℝ),p) := inter_mem (inter_mem (hA.mem_nhds hAp) (hB.mem_nhds hBp))
    (inter_mem hnF hnG)
  obtain ⟨I,U,hI,hI₀,hU,hUp,hSub⟩ := mem_nhds_prod_iff'.mp hQ
  obtain ⟨r,hr,hrI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hI₀)
  let J := Ioo (-r) r
  have h0 : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hr,hr⟩
  have hJI : J ⊆ I := by
    rw [Real.ball_eq_Ioo] at hrI
    simpa only [zero_sub,zero_add] using hrI
  have hRect {t : ℝ} {x : M} (ht : t ∈ J) (hx : x ∈ U) : (t,x) ∈ Q :=
    hSub ⟨hJI ht,hx⟩
  have hTime : J ⊆ Ioo (-F.radius) F.radius ∩ Ioo (-G.radius) G.radius := by
    intro t ht
    have ht' := hRect ht hUp
    exact ⟨ht'.1.1.1,ht'.1.2.1⟩
  have hSpace : U ⊆ F.neighborhood ∩ G.neighborhood := by
    intro x hx
    have hx' := hRect h0 hx
    exact ⟨hx'.1.1.2,hx'.1.2.2⟩
  have hMoves (x : M) (hx : x ∈ U) (t : ℝ) (ht : t ∈ J) :
      F.timeMap (t,x) ∈ G.neighborhood ∧ G.timeMap (t,x) ∈ F.neighborhood :=
    (hRect ht hx).2
  refine ⟨r,hr,U,hU,hUp,hTime,hSpace,hMoves,?_⟩
  intro x hx s hs t ht
  let f : M → M := fun q => F.timeMap (s,q)
  let g : ℝ → M := fun u => G.timeMap (u,x)
  let α := f ∘ g
  let β : ℝ → M := fun u => G.timeMap (u,f x)
  have hfx : f x ∈ G.neighborhood := (hMoves x hx s hs).1
  have hg : IsMIntegralCurveOn (I := IE) g Y J :=
    (G.equation x (hSpace hx).2).mono (fun _ hu => (hTime hu).2)
  have hβ : IsMIntegralCurveOn (I := IE) β Y J :=
    (G.equation (f x) hfx).mono (fun _ hu => (hTime hu).2)
  have hfD (q : M) (hq : q ∈ F.neighborhood) : MDifferentiableAt IE IE f q := by
    have hFq : ContMDiffAt IT IE ∞ F.timeMap (s,q) :=
      F.smooth.contMDiffAt (hA.mem_nhds ⟨(hTime hs).1,hq⟩)
    have he : ContMDiffAt IE IT ∞ (fun y : M => (s,y)) q :=
      contMDiffAt_const.prodMk contMDiffAt_id
    exact (hFq.comp q he).mdifferentiableAt (by simp)
  have hα : IsMIntegralCurveOn (I := IE) α Y J := by
    intro u hu
    have hgu : g u ∈ F.neighborhood := (hMoves x hx u hu).2
    have h := (hfD (g u) hgu).hasMFDerivAt.comp_hasMFDerivWithinAt u (hg u hu)
    let D : E →L[ℝ] E := mfderiv IE IE f (g u)
    have hD : D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from Y (g u))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (show E from Y (f (g u))) := by
      apply ContinuousLinearMap.ext
      intro a
      change D (a • (show E from Y (g u))) = a • (show E from Y (f (g u)))
      exact (D.map_smul a (Y (g u))).trans
        (congrArg (fun b : E => a • b) (hPush s (hTime hs).1 (g u) hgu))
    exact (congrArg (fun C : ℝ →L[ℝ] E => HasMFDerivWithinAt IR IE α J u C) hD).mp h
  have hInit : α 0 = β 0 := by
    change f (G.timeMap (0,x)) = G.timeMap (0,f x)
    rw [G.initial x (hSpace hx).2,G.initial (f x) hfx]
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hY hα hβ hInit ht

end CannasHarness.Smooth.Ch18LocalFlowCommutation
