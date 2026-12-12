import CannasHarness.Chapter11ViterboActualFiniteSublevelDeformation
import Mathlib.Topology.ContinuousMap.Basic

/-! Boundary-fixed compact-parameter minimax. The analytical critical
point is constructed from an explicit deformation; the separate
geometric linking assertion is a visible premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter Topology
open scoped NNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualBoundaryMinimax
open Ch11ViterboActualFiniteSublevelDeformation
variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace Q] [CompactSpace Q] [Nonempty Q]

theorem actual_viterbo_boundary_minimax_critical (f : E→ℝ) (p : E→E)
    (hD : ∀x,HasFDerivAt f (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p)
    (hPS : ∀ u : ℕ→E,Tendsto (p∘u) atTop (𝓝 0) →
      ∃ x : E,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧ p x=0)
    (g₀ : C(Q,E)) (B : Set Q) (a b : ℝ) (hab : a<b)
    (hB : ∀z∈B,f (g₀ z)≤a)
    (hLink : ∀g : C(Q,E),EqOn g g₀ B→∃ z : Q,b≤f (g z)) :
    ∃ x : E,p x=0 ∧ b≤f x ∧ f x≤sSup (range (f∘g₀)) := by
  have hf : Continuous f := (show Differentiable ℝ f from fun x=>(hD x).differentiableAt).continuous
  let e : C(Q,E)→ℝ := fun g=>sSup (range (f∘g))
  let U : Set C(Q,E) := {g | EqOn g g₀ B}
  let V : Set ℝ := e '' U
  have hUb (g : C(Q,E)) : BddAbove (range (f∘g)) := 
    (isCompact_range (hf.comp g.continuous)).bddAbove
  have hLe (g : C(Q,E)) (z : Q) : f (g z)≤e g := le_csSup (hUb g) (mem_range_self z)
  have hSup (g : C(Q,E)) (h : ℝ) (hg : ∀z : Q,f (g z)≤h) : e g≤h := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨z,rfl⟩
    exact hg z
  have hg₀ : g₀∈U := fun _ _=>rfl
  have hVne : V.Nonempty := ⟨e g₀,mem_image_of_mem e hg₀⟩
  have hVlo (v : ℝ) (hv : v∈V) : b≤v := by
    obtain ⟨g,hg,rfl⟩ := hv
    obtain ⟨z,hz⟩ := hLink g hg
    exact hz.trans (hLe g z)
  have hVbd : BddBelow V := ⟨b,fun _ hx=>hVlo _ hx⟩
  let c := sInf V
  have hbC : b≤c := le_csInf hVne hVlo
  have hcUp : c≤e g₀ := csInf_le hVbd (mem_image_of_mem e hg₀)
  suffices h : ∃x : E, f x=c ∧ p x=0 by
    obtain ⟨x,hx,hd⟩ := h
    exact ⟨x,hd,hx ▸ hbC,hx ▸ hcUp⟩
  by_contra! hReg
  have hac : a<c := hab.trans_le hbC
  let upper := (c-a)/3
  have hp : 0<upper := div_pos (sub_pos.mpr hac) (by norm_num)
  obtain ⟨δ,η,hδ,hδmax,hη,_,_,hFix,hPush,_⟩ :=
    actual_viterbo_regular_sublevel_equivariant_deformation f p hD hL hPS c upper hp hReg
  have hA : a≤c-2*δ := by
    have hu : δ≤(c-a)/3 := hδmax
    linarith only [hu,hac]
  have hNear : ∃ v∈V,v<c+δ := by
    by_contra! hn
    have hh : c+δ≤c := le_csInf hVne hn
    linarith only [hh,hδ]
  obtain ⟨v,⟨g,hg,hgV⟩,hgv⟩ := hNear
  let G : C(Q,E) := ⟨(fun z=>η (1,g z)),hη.comp (continuous_const.prodMk g.continuous)⟩
  have hG : G∈U := by
    intro z hz
    change η (1,g z)=g₀ z
    rw [hg hz,hFix 1 (right_mem_Icc.mpr zero_le_one) (g₀ z) ((hB z hz).trans hA)]
  have hGL : e G≤c-δ := hSup G _ fun z=>
    hPush (g z) ((hLe g z).trans (hgV ▸ hgv.le))
  have hGC : c≤e G := csInf_le hVbd (mem_image_of_mem e hG)
  linarith only [hGC,hGL,hδ]

#print axioms actual_viterbo_boundary_minimax_critical
end CannasHarness.Smooth.Ch11ViterboActualBoundaryMinimax
