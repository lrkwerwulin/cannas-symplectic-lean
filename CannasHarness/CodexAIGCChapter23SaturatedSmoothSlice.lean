import CannasHarness.CodexAIGCChapter23EmbeddedSliceTransfer
import CannasHarness.CodexAIGCChapter23SliceSmoothInverse

/-! Cannas da Silva §23.2 PDF152:b001: the true smooth action product
with a shrunken open transverse parameter patch has open saturated image and
a smooth inverse, expressed in ordinary product charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23ProperSlice
open Ch23MomentImage

section Topological
variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [ProperSMul G X]

/-- Transfer the V180 open embedding on the actual slice image back to
an open subset of the original parameter space. -/
theorem exists_globalParameterOpenProduct (s : Y → X) (y₀ : Y)
    (e : OpenPartialHomeomorph (G × Y) X) (h₀ : ((1 : G),y₀) ∈ e.source)
    (he : EqOn e (fun gy : G × Y ↦ gy.1 • s gy.2) e.source)
    (hfree : ∀ g : G, g • s y₀ = s y₀ → g = 1) :
    ∃ (U : Set G) (W : Set Y), IsOpen U ∧ (1 : G) ∈ U ∧ IsOpen W ∧ y₀ ∈ W ∧
      U ×ˢ W ⊆ e.source ∧
      IsOpenEmbedding (fun gw : G × W ↦ gw.1 • s gw.2.val) := by
  obtain ⟨U,V,hU,h1,hV,hy,A,d,hA,hd,hd'⟩ :=
    exists_embedded_slice_local_product s y₀ e h₀ he
  let S := range (fun v : V ↦ s v.val)
  let p := A ⟨y₀,hy⟩
  have hp : p.val = s y₀ := hA _
  have hpfree : ∀ g : G, g • p.val = p.val → g = 1 := fun g hg ↦ hfree g (hp ▸ hg)
  obtain ⟨W,hW,hw,_,hemb⟩ := exists_openEmbedding_sliceAction p hpfree hU h1
    isOpen_univ (mem_univ p) d hd hd'
  let B : Set V := A ⁻¹' W
  let j : V → Y := Subtype.val
  let N := j '' B
  have hN : IsOpen N := hV.isOpenEmbedding_subtypeVal.isOpenMap _
    (hW.preimage A.continuous)
  have hNy : y₀ ∈ N := ⟨⟨y₀,hy⟩,hw,rfl⟩
  let F : B ≃ₜ N := (IsEmbedding.subtypeVal (p := (· ∈ V))).homeomorphImage B
  let C : B ≃ₜ W := A.subtype (fun _ ↦ Iff.rfl)
  let T : N ≃ₜ W := F.symm.trans C
  have hT (v : N) : (T v).val.val = s v.val := by
    have h := congrArg Subtype.val (F.apply_symm_apply v)
    change j (F.symm v).val = v.val at h
    change (A (F.symm v).val).val = s v.val
    rw [hA]
    exact congrArg s h
  have hglob : IsOpenEmbedding (fun gv : G × N ↦ gv.1 • s gv.2.val) := by
    let J := (Homeomorph.refl G).prodCongr T
    have H := hemb.comp J.isOpenEmbedding
    have hEq : (sliceAction W ∘ J) = (fun gv : G × N ↦ gv.1 • s gv.2.val) := by
      funext gv
      change gv.1 • (T gv.2).val.val = gv.1 • s gv.2.val
      rw [hT]
    rwa [hEq] at H
  obtain ⟨U₀,N₀,hU₀,h1₀,hN₀,hy₀,hbox⟩ := mem_nhds_prod_iff'.mp (e.open_source.mem_nhds h₀)
  let R := N ∩ N₀
  have hR : IsOpen R := hN.inter hN₀
  have hRN : R ⊆ N := inter_subset_left
  let i : R → N := Set.inclusion hRN
  have hi : IsOpenEmbedding i :=
    IsOpenEmbedding.inclusion hRN (hR.preimage continuous_subtype_val)
  exact ⟨U₀,R,hU₀,h1₀,hR,⟨hNy,hy₀⟩,fun _ h ↦ hbox ⟨h.1,h.2.2⟩,
    hglob.comp ((IsOpenEmbedding.id (X := G)).prodMap hi)⟩

end Topological
section Smooth

variable {D G E X K : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X]

/-- Globalize a genuine local smooth action product to a smooth
partial-homeomorphism on the original, open transverse parameters. -/
theorem exists_saturatedSmoothProduct (ψ : SmoothAction D G E X) (s : K → X) (k₀ : K)
    (e : OpenPartialHomeomorph (G × K) X) (he₀ : (1,k₀) ∈ e.source)
    (he : EqOn e (fun gx : G × K ↦ ψ.action gx.1 (s gx.2)) e.source)
    (heF : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ e e.source)
    (heI : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ e.symm e.target)
    (hfree : ∀ g : G, ψ.action g (s k₀) = s k₀ → g = 1) :
    ∃ (W : Set K) (d : OpenPartialHomeomorph (G × K) X),
      IsOpen W ∧ k₀ ∈ W ∧ d.source = univ ×ˢ W ∧
      s k₀ ∈ d.target ∧
      (∀ (g : G) (x : X), x ∈ d.target → ψ.action g x ∈ d.target) ∧
      EqOn d (fun gx : G × K ↦ ψ.action gx.1 (s gx.2)) d.source ∧
      ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ d.symm d.target := by
  letI : MulAction G X := ψ.toMulAction
  haveI : ContinuousSMul G X := ⟨ψ.smooth.continuous⟩
  haveI : ProperSMul G X := compactAction_proper
  haveI : IsTopologicalGroup G := {
    continuous_mul := (contMDiff_mul 𝓘(ℝ,D) ∞).continuous
    continuous_inv := (contMDiff_inv 𝓘(ℝ,D) ∞).continuous }
  obtain ⟨U,W,hU,h1,hW,hk₀,hbox,hemb⟩ := exists_globalParameterOpenProduct s k₀ e he₀ he hfree
  let F : G × W → X := fun z ↦ ψ.action z.1 (s z.2.val)
  let J : G × W → G × K := Prod.map id Subtype.val
  have hJ : IsOpenEmbedding J := (IsOpenEmbedding.id (X := G)).prodMap hW.isOpenEmbedding_subtypeVal
  haveI : Nonempty (G × W) := ⟨(1,⟨k₀,hk₀⟩)⟩
  haveI : Nonempty X := ⟨s k₀⟩
  let a := hemb.toOpenPartialHomeomorph F
  let d := a.lift_openEmbedding hJ
  have hsrc : d.source = univ ×ˢ W := by
    ext z
    rcases z with ⟨g,k⟩
    constructor
    · rintro ⟨⟨g',k'⟩,_,hz⟩
      have hkk : k'.val = k := congrArg Prod.snd hz
      exact ⟨mem_univ _,hkk ▸ k'.property⟩
    · intro hz
      refine ⟨(g,⟨k,hz.2⟩),?_,rfl⟩
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
      exact mem_univ _
  have htgt : d.target = range F := IsOpenEmbedding.toOpenPartialHomeomorph_target F hemb
  have hd : EqOn d (fun gx : G × K ↦ ψ.action gx.1 (s gx.2)) d.source := by
    rintro _ ⟨z,_,rfl⟩
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    rfl
  have hsk : s k₀ ∈ d.target := by
    rw [htgt]
    exact ⟨(1,⟨k₀,hk₀⟩),ψ.one _⟩
  have hinv (g : G) (x : X) (hx : x ∈ d.target) : ψ.action g x ∈ d.target := by
    rw [htgt] at hx ⊢
    obtain ⟨⟨k,t⟩,rfl⟩ := hx
    exact ⟨(g*k,t),ψ.mul _ _ _⟩
  have hs : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ s W := by
    let j : K → G × K := fun k ↦ (1,k)
    have hj : ContMDiff 𝓘(ℝ,K) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ j :=
      contMDiff_const.prodMk contMDiff_id
    apply (heF.comp hj.contMDiffOn (fun k hk ↦ hbox ⟨h1,hk⟩)).congr
    intro k hk
    change s k = e ((1 : G),k)
    rw [he (hbox ⟨h1,hk⟩)]
    exact (ψ.one _).symm
  have hdf : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ d d.source := by
    have h1' : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,D) ∞
        (Prod.fst : G × K → G) d.source := contMDiff_fst.contMDiffOn
    have h2' : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ (s ∘ Prod.snd) d.source :=
      hs.comp contMDiff_snd.contMDiffOn (fun z hz ↦ (hsrc ▸ hz).2)
    exact (ψ.smooth.comp_contMDiffOn (h1'.prodMk h2')).congr hd
  refine ⟨W,d,hW,hk₀,hsrc,hsk,hinv,hd,hdf,?_⟩
  intro x hx
  let g := (d.symm x).1
  let k := (d.symm x).2
  have hw : k ∈ W := (hsrc ▸ d.map_target hx).2
  let T : X → X := ψ.action g⁻¹
  let L : G × K → G × K := fun z ↦ (g * z.1,z.2)
  have hTx : T x = s k := by
    have h₀' : ψ.action g (s k) = x :=
      (hd (d.map_target hx)).symm.trans (d.right_inv hx)
    change ψ.action g⁻¹ x = s k
    rw [← h₀',← ψ.mul,inv_mul_cancel,ψ.one]
  have hp : ((1 : G),k) ∈ e.source := hbox ⟨h1,hw⟩
  have hTe : T x = e (1,k) := by
    rw [hTx, he hp]
    exact (ψ.one _).symm
  have hxT : T x ∈ e.target := hTe ▸ e.map_source hp
  have hsTx : e.symm (T x) = (1,k) := hTe.symm ▸ e.left_inv hp
  have hTsm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ T :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hLsm : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,K)) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ L :=
    (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd
  have hEsm := (heI _ hxT).contMDiffAt (e.open_target.mem_nhds hxT)
  have hloc := hLsm.contMDiffAt.comp x (hEsm.comp x (hTsm.contMDiffAt (x := x)))
  apply (hloc.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hTV : ContinuousAt (e.symm ∘ T) x :=
    (e.continuousOn_symm _ hxT).continuousAt (e.open_target.mem_nhds hxT) |>.comp
      hTsm.continuous.continuousAt
  have hcenter : (e.symm ∘ T) x ∈ U ×ˢ W := by
    change e.symm (T x) ∈ U ×ˢ W
    rw [hsTx]
    exact ⟨h1,hw⟩
  have hRect : ∀ᶠ y in 𝓝 x, e.symm (T y) ∈ U ×ˢ W :=
    hTV ((hU.prod hW).mem_nhds hcenter)
  have hdT : ∀ᶠ y in 𝓝 x, T y ∈ e.target :=
    hTsm.continuous.continuousAt (e.open_target.mem_nhds hxT)
  filter_upwards [hRect,hdT,d.open_target.mem_nhds hx] with y hy ht hy'
  let b := e.symm (T y)
  have hb : L b ∈ d.source := hsrc.symm ▸ ⟨mem_univ _,hy.2⟩
  have hc : d (L b) = y := by
    rw [hd hb]
    change ψ.action (g * b.1) (s b.2) = y
    have hbe : e b = ψ.action b.1 (s b.2) := he (hbox hy)
    have heT : e b = T y := e.right_inv ht
    rw [ψ.mul, ← hbe, heT]
    change ψ.action g (ψ.action g⁻¹ y) = y
    rw [← ψ.mul,mul_inv_cancel,ψ.one]
  change d.symm y = L b
  exact (congrArg d.symm hc).symm.trans (d.left_inv hb)

#print axioms exists_globalParameterOpenProduct
#print axioms exists_saturatedSmoothProduct
end Smooth

section Level

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)
local notation "Z" => {x : M // μ x = 0}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))

/-- The literal regular zero level with its installed atlas has an actual
smooth saturated orbit product near each free point. -/
theorem exists_regularZeroSaturatedSmoothSlice (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) (hfree : ∀ g : G, ψ.action g p.val = p.val → g = 1) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
    let a := regularZeroSmoothAction ψ η μ h hr
    ∃ (K : Submodule ℝ Q) (W : Set K) (d : OpenPartialHomeomorph (G × K) Z),
      IsCompl (orbitLinear a p).range K ∧ IsOpen W ∧ 0 ∈ W ∧ d.source = univ ×ˢ W ∧
      p ∈ d.target ∧ (∀ (g : G) (x : Z), x ∈ d.target → a.action g x ∈ d.target) ∧
      EqOn d (chartSliceProduct a p K) d.source ∧
      ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,Q) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ,Q) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ d.symm d.target := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  let a := regularZeroSmoothAction ψ η μ h hr
  obtain ⟨K,hK,e,he₀,he,hf,hi⟩ := exists_regularZeroSliceLocalSmoothProduct ψ η μ h hr p
  have hs : chartSlice p K 0 = p := chartSlice_zero p K
  have hfree' : ∀ g : G, a.action g (chartSlice p K 0) = chartSlice p K 0 → g = 1 := by
    intro g hg
    rw [hs] at hg
    exact hfree g (congrArg Subtype.val hg)
  obtain ⟨W,d,hW,h0,hsrc,hp,hSat,hEq,hF,hI⟩ :=
    exists_saturatedSmoothProduct a (chartSlice p K) 0 e he₀ he hf hi hfree'
  rw [hs] at hp
  exact ⟨K,W,d,hK,hW,h0,hsrc,hp,hSat,hEq,hF,hI⟩

#print axioms exists_regularZeroSaturatedSmoothSlice
end Level

end CannasHarness.Smooth.Ch23ProperSlice
