import CannasHarness.Chapter11ViterboActualTransverseCollarJet
import CannasHarness.Chapter06RiemannianCompactLocalDiffeomorph
import CannasHarness.Chapter06RiemannianRestrictActualDiffeomorph

/-! One genuine product collar, with a smooth inverse of the
actual given flow-out, from pointwise transversality. Compactness
handles far collisions, and then gives a uniform signed time for
the entirety of the original embedded hypersurface. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 430000
noncomputable section
open Set Function Filter Topology Metric Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualUniformTransverseProduct
open Ch06RiemannianCoordinates Ch11ViterboActualTransverseCollarJet
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [CompactSpace M] [Nonempty M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IM" => 𝓘(ℝ,F)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IM

theorem actual_viterbo_compact_transverse_flow_out_has_uniform_product_collar
    (Φ : ℝ×M→E) (hΦ : ContMDiff IP IE ∞ Φ)
    (i : M→E) (hi : Injective i) (h0 : ∀p,Φ (0,p)=i p) (Y : M→E)
    (hT : ∀p,HasDerivAt (fun s : ℝ=>Φ (s,p)) (Y p) 0)
    (hDF : ∀p,Injective (mfderiv IM IE i p))
    (hTr : ∀p,Y p∉range (mfderiv IM IE i p))
    (hd : Module.finrank ℝ E=1+Module.finrank ℝ F)
    {W : Set E} (hW : IsOpen W) (hIW : ∀p,i p∈W) :
    ∃ (r : ℝ) (e : PartialDiffeomorph IP IE (ℝ×M) E ∞),0<r ∧
      e.source=Ioo (-(3*r)) (3*r)×ˢ (univ : Set M) ∧ e.target⊆W ∧ EqOn e Φ e.source := by
  let K : Set (ℝ×M) := ({0} : Set ℝ)×ˢuniv
  let O : Set (ℝ×M) := Φ ⁻¹' W
  have hK : IsCompact K := isCompact_singleton.prod isCompact_univ
  have hO : IsOpen O := hW.preimage hΦ.continuous
  have hS : K⊆O := by
    rintro ⟨s,p⟩ hs
    obtain rfl : s=0 := hs.1
    change Φ (0,p)∈W
    rw [h0]
    exact hIW p
  have hI : InjOn Φ K := by
    rintro ⟨s,p⟩ hs ⟨t,q⟩ ht h
    obtain rfl : s=0 := hs.1
    obtain rfl : t=0 := ht.1
    rw [h0,h0] at h
    exact Prod.ext rfl (hi h)
  have hD (z : ℝ×M) (hz : z∈K) : IsLocalDiffeomorphAt IP IE ∞ Φ z := by
    obtain ⟨t,p⟩ := z
    obtain rfl : t=0 := hz.1
    exact actual_viterbo_local_transverse_flow_chart_at_zero Φ hΦ i h0 Y hT hDF hTr hd p
  obtain ⟨e,hKe,hEo,hEq⟩ := compact_partialDiffeomorph_of_local hK hO hS Φ hΦ.contMDiffOn hI hD
  obtain ⟨A,B,hA,_,h0A,hMB,hAB⟩ :=
    generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) (isCompact_univ (X:=M)) e.open_source hKe
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds (h0A (mem_singleton 0)))
  let r := δ/4
  have hr : 0<r := by dsimp [r]; positivity
  let P : Set (ℝ×M) := Ioo (-(3*r)) (3*r)×ˢuniv
  have hP : IsOpen P := isOpen_Ioo.prod isOpen_univ
  have hInc : P⊆e.source := by
    intro z hz
    apply hAB
    refine ⟨hball ?_,hMB (mem_univ _)⟩
    change dist z.1 (0:ℝ)<δ
    rw [Real.dist_eq,sub_zero,abs_lt]
    have hZ : -(3*(δ/4))<z.1 ∧ z.1<3*(δ/4) := hz.1
    exact ⟨by linarith only [hZ.1,hδ],by linarith only [hZ.2,hδ]⟩
  let d := restrictActualPartialDiffeomorph e hP
  obtain ⟨hs,ht,hf,_⟩ := restrictActualPartialDiffeomorph_shape e hP
  have hdS : d.source=P := hs.trans (inter_eq_right.mpr hInc)
  have hdW : d.target⊆W := by
    intro x hx
    have hxt : x∈e.target := (ht ▸ hx).1
    have hu : e.symm x∈e.source := e.toPartialEquiv.map_target hxt
    have hh := hEo hu
    change Φ (e.symm x)∈W at hh
    have hRight : e (e.symm x)=x := e.toPartialEquiv.right_inv hxt
    have hEq' : e (e.symm x)=Φ (e.symm x) := hEq hu
    exact hRight ▸ (hEq'.symm ▸ hh)
  exact ⟨r,d,hr,hdS,hdW,fun z hz=>(congrFun hf z).trans (hEq (hInc (hdS ▸ hz)))⟩

#print axioms actual_viterbo_compact_transverse_flow_out_has_uniform_product_collar
end CannasHarness.Smooth.Ch11ViterboActualUniformTransverseProduct
