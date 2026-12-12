import CannasHarness.Chapter28ActualOrbitSliceProductInverse
import CannasHarness.Chapter28ActualNormalStabilizerAction

/-! True no-extra-intersections for a shrunken original invariant slice.
Both local stabilizer factorization and product injectivity are DERIVED
from original geometry. Properness globalizes to ALL g in the actual G.
This is not yet a topological/smooth associated-bundle homeomorphism. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSliceNoExtraIntersections
open CannasHarness.Smooth
open CannasHarness.NativeInvariantNeighborhood
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitSliceProductInverse
open CannasHarness.Chapter28ActualNormalStabilizerAction
open CannasHarness.Chapter28ActualStabilizerTransporterShrink
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)
variable (ψ : SmoothAction D G E M) (p : M) {L N : Submodule ℝ E}
  (C : ActualStabilizerTransverseChart ψ p L N)

/-- Actual global no-extra-intersections after H-invariant shrinking.
The local G-factorization, product inverse, stabilizer-neighborhood
control and properness shrink are all constructed, not hypotheses. -/
theorem exists_actual_global_slice_no_extra_intersections
    (hL : L = (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range) :
    letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    ∃ V : Set N, IsOpen V ∧ (0 : N) ∈ V ∧ V ⊆ {v : N | v.val ∈ C.chart.target} ∧
      (∀ h : ↥(ψ.stabilizer p), ∀ v : N, h • v ∈ V ↔ v ∈ V) ∧
      ∀ (g : G) (v w : N), v ∈ V → w ∈ V →
        ψ.action g (C.chart.symm v.val) = C.chart.symm w.val → g ∈ ψ.stabilizer p := by
  let H := ↥(ψ.stabilizer p)
  letI : MulAction H N := normalAction ψ p C
  have hCont : Continuous (fun z : H × N ↦ z.1 • z.2) := normalAction_continuous ψ p C
  obtain ⟨Q⟩ := exists_actual_original_orbit_local_factorization ψ p
  obtain ⟨e,he0,heSub,heEq,_,_⟩ := exists_actual_orbit_slice_product_inverse ψ p C Q hL
  obtain ⟨A,V0,hAo,hV0o,hAc,hV00,hBox⟩ := isOpen_prod_iff.mp e.open_source Q.center (0 : N) he0
  have hV0Target (v : N) (hv : v ∈ V0) : v.val ∈ C.chart.target :=
    (heSub (hBox (show (Q.center,v) ∈ A ×ˢ V0 from ⟨hAc,hv⟩))).2
  let V := invariantCore (G := H) V0
  have hVo : IsOpen V := isOpen_invariantCore hCont hV0o
  have hV0 : (0 : N) ∈ V := by
    intro h
    rw [normalAction_zero ψ p C]
    exact hV00
  have hVSub : V ⊆ V0 := invariantCore_subset V0
  have hVT (v : N) (hv : v ∈ V) : v.val ∈ C.chart.target := hV0Target v (hVSub hv)
  have hVI (h : H) (v : N) : h • v ∈ V ↔ v ∈ V := smul_mem_invariantCore_iff V0 h v
  let U1 := Q.domain ∩ Q.readout ⁻¹' A
  have hU1 : IsOpen U1 := Q.readout_smooth.continuousOn.isOpen_inter_preimage Q.domain_open hAo
  have h1U1 : (1 : G) ∈ U1 := ⟨Q.domain_one,by change Q.readout 1 ∈ A; rw [Q.readout_one]; exact hAc⟩
  have hLocal (g : G) (hg : g ∈ U1) (v w : N) (hv : v ∈ V) (hw : w ∈ V)
      (he : ψ.action g (C.chart.symm v.val) = C.chart.symm w.val) : g ∈ ψ.stabilizer p := by
    obtain ⟨h,hgFactor⟩ := Q.group_factor g hg.1
    have hhv : h • v ∈ V := (hVI h v).mpr hv
    have hq1 : (Q.readout g,h • v) ∈ e.source := hBox ⟨hg.2,hVSub hhv⟩
    have hq2 : (Q.center,w) ∈ e.source := hBox ⟨hAc,hVSub hw⟩
    have hCov := normalAction_inverseChart_equivariant ψ p C h v (hVT v hv)
    have hePair : e (Q.readout g,h • v) = e (Q.center,w) := by
      rw [heEq hq1,heEq hq2]
      change ψ.action (Q.sectionMap (Q.readout g)) (C.chart.symm ((h • v : N).val)) =
        ψ.action (Q.sectionMap Q.center) (C.chart.symm w.val)
      rw [hCov,Q.section_center,ψ.one,← ψ.mul,← hgFactor,he]
    have ha : Q.readout g = Q.center := congrArg Prod.fst (e.injOn hq1 hq2 hePair)
    rw [hgFactor,ha,Q.section_center,one_mul]
    exact h.property
  let UH : Set G := ⋃ h : H, (fun u : G ↦ h.val*u) '' U1
  have hUH : IsOpen UH := isOpen_iUnion (fun h ↦ (isOpenMap_mul_left h.val) _ hU1)
  have hHSub : (ψ.stabilizer p : Set G) ⊆ UH := by
    intro g hg
    refine mem_iUnion.mpr ⟨⟨g,hg⟩,1,h1U1,?_⟩
    exact mul_one g
  have hAllNear (g : G) (hg : g ∈ UH) (v w : N) (hv : v ∈ V) (hw : w ∈ V)
      (he : ψ.action g (C.chart.symm v.val) = C.chart.symm w.val) : g ∈ ψ.stabilizer p := by
    obtain ⟨h,u,hu,rfl⟩ := mem_iUnion.mp hg
    have hiw : h⁻¹ • w ∈ V := (hVI h⁻¹ w).mpr hw
    have hCov := normalAction_inverseChart_equivariant ψ p C h⁻¹ w (hVT w hw)
    have hh := congrArg (ψ.action h.val⁻¹) he
    rw [ψ.mul,← ψ.mul,inv_mul_cancel,ψ.one] at hh
    have huH := hLocal u hu v (h⁻¹ • w) hv hiw (hh.trans hCov.symm)
    exact (ψ.stabilizer p).mul_mem h.property huH
  obtain ⟨W,hWo,hpW,hTrans⟩ := exists_native_actual_stabilizer_transporter_shrink ψ p hUH hHSub
  let σ : N → M := fun v ↦ C.chart.symm v.val
  let T := V ∩ σ ⁻¹' W
  have hTo : IsOpen T := ((C.slice_smooth.mono hVT).continuousOn).isOpen_inter_preimage hVo hWo
  have hT0 : (0 : N) ∈ T := ⟨hV0,by change C.chart.symm 0 ∈ W; rw [C.inverse_center]; exact hpW⟩
  let Z := invariantCore (G := H) T
  have hZo : IsOpen Z := isOpen_invariantCore hCont hTo
  have hZ0 : (0 : N) ∈ Z := by intro h; rw [normalAction_zero ψ p C]; exact hT0
  have hZT : Z ⊆ T := invariantCore_subset T
  refine ⟨Z,hZo,hZ0,fun v hv ↦ hVT v (hZT hv).1,smul_mem_invariantCore_iff T,?_⟩
  intro g v w hv hw he
  have hgu := hTrans g (σ v) (hZT hv).2 (he.symm ▸ (hZT hw).2)
  exact hAllNear g hgu v w (hZT hv).1 (hZT hw).1 he

/-- Fibers of the ACTUAL full G-times-shrunken-slice map are precisely
its ACTUAL stabilizer equivalence, not merely an infinitesimal relation. -/
theorem exists_actual_orbit_slice_fibers_mod_full_stabilizer
    (hL : L = (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range) :
    letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    ∃ V : Set N, IsOpen V ∧ (0 : N) ∈ V ∧ V ⊆ {v : N | v.val ∈ C.chart.target} ∧
      (∀ h : ↥(ψ.stabilizer p), ∀ v : N, h • v ∈ V ↔ v ∈ V) ∧
      ∀ (g k : G) (v w : N), v ∈ V → w ∈ V →
        (ψ.action g (C.chart.symm v.val) = ψ.action k (C.chart.symm w.val) ↔
          ∃ h : ↥(ψ.stabilizer p), g = k*h.val ∧ w = h • v) := by
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  obtain ⟨V,hVo,hV0,hVT,hVI,hNo⟩ := exists_actual_global_slice_no_extra_intersections ψ p C hL
  refine ⟨V,hVo,hV0,hVT,hVI,?_⟩
  intro g k v w hv hw
  constructor
  · intro he
    have hh : ψ.action (k⁻¹*g) (C.chart.symm v.val) = C.chart.symm w.val := by
      have hm := congrArg (ψ.action k⁻¹) he
      simpa only [← ψ.mul,inv_mul_cancel,ψ.one] using hm
    let h : ↥(ψ.stabilizer p) := ⟨k⁻¹*g,hNo (k⁻¹*g) v w hv hw hh⟩
    have hhv : h • v ∈ V := (hVI h v).mpr hv
    have hCov := normalAction_inverseChart_equivariant ψ p C h v (hVT hv)
    have hvw : h • v = w := C.slice_injective (hVT hhv) (hVT hw) (hCov.trans hh)
    refine ⟨h,?_,hvw.symm⟩
    change g = k*(k⁻¹*g)
    simp only [← mul_assoc,mul_inv_cancel,one_mul]
  · rintro ⟨h,rfl,rfl⟩
    rw [ψ.mul,normalAction_inverseChart_equivariant ψ p C h v (hVT hv)]

end CannasHarness.Chapter28ActualSliceNoExtraIntersections
