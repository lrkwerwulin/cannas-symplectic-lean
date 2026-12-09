import CannasHarness.CodexAIGCChapter23SmoothLevelAction

/-! Cannas da Silva §23.2 PDF152:b001, local smooth inverse stage:
the genuine transverse action product on the regular level is a
smooth partial diffeomorphism after shrinking. No saturated smooth
product or quotient atlas is asserted here. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23ProperSlice
open Ch23MomentImage

section Generic
variable {P H M E : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold 𝓘(ℝ,H) ∞ P]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A smooth open partial homeomorphism with invertible differential at its
center has a genuine smooth inverse on a smaller open target. -/
theorem exists_smooth_inverse_shrink (a : OpenPartialHomeomorph P M) (p : P) (hp : p ∈ a.source)
    (ha : ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ a a.source)
    (A : H ≃L[ℝ] E) (hA : A.toContinuousLinearMap = mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) a p) :
    ∃ e : OpenPartialHomeomorph P M, p ∈ e.source ∧ e.source ⊆ a.source ∧
      EqOn e a e.source ∧ ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ e.symm e.target := by
  let c := chartAt H p
  let b := chartAt E (a p)
  let x := c p
  let d := (c.symm.trans a).trans b
  have hc := mem_chart_source H p
  have hb := mem_chart_source E (a p)
  have hx : x ∈ c.target := c.map_source hc
  have hx' : c.symm x = p := c.left_inv hc
  have hxd : x ∈ d.source := by
    refine ⟨⟨hx,?_⟩,?_⟩
    · change c.symm x ∈ a.source
      rwa [hx']
    · change a (c.symm x) ∈ b.source
      rwa [hx']
  have hcs : ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hbs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ b b.source := contMDiffOn_chart
  have hd : ContDiffOn ℝ ∞ d d.source := by
    have hmid : ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ (a ∘ c.symm) d.source :=
      ha.comp (hcs.mono (fun _ hz ↦ hz.1.1)) (fun _ hz ↦ hz.1.2)
    exact (hbs.comp hmid (fun _ hz ↦ hz.2)).contDiffOn
  have hcd : c.MDifferentiable 𝓘(ℝ,H) 𝓘(ℝ,H) := mdifferentiable_chart p
  have hbd : b.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart (a p)
  let Ac : H ≃L[ℝ] H := (hcd.mfderiv hc).symm
  let Ab : E ≃L[ℝ] E := hbd.mfderiv hb
  let T := (Ac.trans A).trans Ab
  have ha₁ : MDifferentiableAt 𝓘(ℝ,H) 𝓘(ℝ,E) a (c.symm x) :=
    hx'.symm ▸ ((ha p hp).contMDiffAt (a.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hb₁ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) b (a (c.symm x)) := by
    rw [hx']
    exact hbd.mdifferentiableAt hb
  have hT : fderiv ℝ d x = T.toContinuousLinearMap := by
    have hm₁ := hcd.mdifferentiableAt_symm hx
    change fderiv ℝ (b ∘ ((a : P → M) ∘ c.symm)) x = _
    rw [← mfderiv_eq_fderiv, mfderiv_comp x hb₁ (ha₁.comp x hm₁), mfderiv_comp x ha₁ hm₁]
    change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) b (a (c.symm x))).comp
      ((mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) a (c.symm x)).comp
        (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,H) c.symm x)) = _
    rw [hx', ← hA]
    rfl
  let OK : Set (H →L[ℝ] E) := range (fun L : H ≃L[ℝ] E ↦ L.toContinuousLinearMap)
  have hOK : IsOpen OK := ContinuousLinearEquiv.isOpen
  have hDF : ContinuousOn (fderiv ℝ (d : H → E)) d.source := by
    intro y hy
    exact (((hd y hy).contDiffAt (d.open_source.mem_nhds hy)).fderiv_right (m := ∞)
      (by simp)).continuousAt.continuousWithinAt
  let U := d.source ∩ (fderiv ℝ (d : H → E)) ⁻¹' OK
  have hU : IsOpen U := hDF.isOpen_inter_preimage d.open_source hOK
  have hxU : x ∈ U := ⟨hxd,T,hT.symm⟩
  let k := d.restrOpen U hU
  have hkInv : ContDiffOn ℝ ∞ k.symm k.target := by
    intro z hz
    have hzs : k.symm z ∈ k.source := k.map_target hz
    have hy : k.symm z ∈ d.source := hzs.1
    obtain ⟨L,hL⟩ := hzs.2.2
    have hAt := (hd _ hy).contDiffAt (d.open_source.mem_nhds hy)
    have hder : HasFDerivAt k L.toContinuousLinearMap (k.symm z) := by
      change L.toContinuousLinearMap = fderiv ℝ (d : H → E) (k.symm z) at hL
      change HasFDerivAt (d : H → E) L.toContinuousLinearMap (k.symm z)
      rw [hL]
      exact (hAt.differentiableAt (by simp)).hasFDerivAt
    exact (k.contDiffAt_symm hz hder hAt).contDiffWithinAt
  let e := (c.trans k).trans b.symm
  have hep : p ∈ e.source := by
    refine ⟨⟨hc,⟨hxd,hxU⟩⟩,?_⟩
    change b (a (c.symm x)) ∈ b.target
    rw [hx']
    exact b.map_source hb
  have hes : e.source ⊆ a.source := by
    intro q hq
    have hh : c.symm (c q) ∈ a.source := hq.1.2.1.1.2
    rwa [c.left_inv hq.1.1] at hh
  have he : EqOn e a e.source := by
    intro q hq
    change b.symm (b (a (c.symm (c q)))) = a q
    have hab : a (c.symm (c q)) ∈ b.source := hq.1.2.1.2
    rw [b.left_inv hab, c.left_inv hq.1.1]
  refine ⟨e,hep,hes,he,(ha.mono hes).congr he,?_⟩
  have htarget (q : M) (hq : q ∈ e.target) :
      q ∈ b.source ∧ b q ∈ k.target ∧ k.symm (b q) ∈ c.target := hq
  have hin : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ (k.symm ∘ b) e.target :=
    hkInv.contMDiffOn.comp (hbs.mono (fun q hq ↦ (htarget q hq).1))
      (fun q hq ↦ (htarget q hq).2.1)
  exact hcs.comp hin (fun q hq ↦ (htarget q hq).2.2)

#print axioms exists_smooth_inverse_shrink
end Generic

section Slice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,D) ∞ G] in
/-- The literal transverse orbit product is jointly smooth on an open
neighborhood, not only at the center (a separate issue for C∞). -/
theorem exists_chartSliceProduct_smoothOn (ψ : SmoothAction D G E M) (p : M)
    (K : Submodule ℝ E) :
    ∃ U : Set (G × K), IsOpen U ∧ (1,0) ∈ U ∧
      ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ (chartSliceProduct ψ p K) U := by
  let c := chartAt E p
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p
  let a : K → E := fun v ↦ c p + B v.val
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (B.contDiff.comp K.subtypeL.contDiff)
  have h0 : a 0 = c p := by simp [a]
  let V := a ⁻¹' c.target
  let U := (Prod.snd : G × K → K) ⁻¹' V
  have hU : IsOpen U := (c.open_target.preimage ha.continuous).preimage continuous_snd
  have hp : (1,0) ∈ U := by
    change a 0 ∈ c.target
    rw [h0]
    exact c.map_source (mem_chart_source E p)
  have hcs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hs : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (chartSlice p K) V :=
    hcs.comp ha.contMDiff.contMDiffOn (fun _ h ↦ h)
  have h2 : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,K) ∞
      (Prod.snd : G × K → K) := contMDiff_snd
  have hp2 : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞
      (fun q : G × K ↦ chartSlice p K q.2) U := hs.comp h2.contMDiffOn (fun _ h ↦ h)
  have hp1 : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,D) ∞
      (Prod.fst : G × K → G) U := contMDiff_fst.contMDiffOn
  exact ⟨U,hU,hp,ψ.smooth.comp_contMDiffOn (hp1.prodMk hp2)⟩

/-- Actual group-times-slice product with both directions smooth on their
entire open domains, obtained by strengthening the V181 local inverse. -/
theorem exists_chartSliceLocalSmoothProduct (ψ : SmoothAction D G E M) (p : M)
    (ho : Function.Injective (orbitLinear ψ p)) :
    ∃ K : Submodule ℝ E, IsCompl (orbitLinear ψ p).range K ∧
      ∃ e : OpenPartialHomeomorph (G × K) M, (1,0) ∈ e.source ∧
        EqOn e (chartSliceProduct ψ p K) e.source ∧
        ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ e.symm e.target := by
  obtain ⟨K,hK,e,he,heq⟩ := exists_chartSliceLocalProduct ψ p ho
  obtain ⟨U,hU,hp,hsmooth⟩ := exists_chartSliceProduct_smoothOn ψ p K
  let a := e.restrOpen U hU
  have ha : ((1 : G), (0 : K)) ∈ a.source := ⟨he,hp⟩
  obtain ⟨A,hA⟩ := chartSliceProduct_mfderiv_equiv ψ p ho K hK
  have hA' : A.toContinuousLinearMap =
      mfderiv (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) a (1,0) := by
    have hev : (a : G × K → M) =ᶠ[𝓝 ((1 : G),(0 : K))] chartSliceProduct ψ p K := by
      filter_upwards [e.open_source.mem_nhds he] with q hq
      exact heq hq
    exact hA.trans hev.mfderiv_eq.symm
  have has : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ a a.source :=
    (hsmooth.mono (fun _ h ↦ h.2)).congr (fun _ h ↦ heq h.1)
  letI : ChartedSpace (D × K) (G × K) :=
    (inferInstance : ChartedSpace (ModelProd D K) (G × K))
  let I := 𝓘(ℝ,D).prod 𝓘(ℝ,K)
  have hI : 𝓘(ℝ,D × K) = I := modelWithCornersSelf_prod
  haveI : IsManifold 𝓘(ℝ,D × K) ∞ (G × K) := hI ▸ (inferInstance : IsManifold I ∞ (G × K))
  letI : CompleteSpace (D × K) := FiniteDimensional.complete ℝ (D × K)
  have hA'' : A.toContinuousLinearMap = mfderiv 𝓘(ℝ,D × K) 𝓘(ℝ,E) a (1,0) := by
    rw [hI]; exact hA'
  have has' : ContMDiffOn 𝓘(ℝ,D × K) 𝓘(ℝ,E) ∞ a a.source := by
    rw [hI]; exact has
  obtain ⟨d,hd,hdsub,hda,hdf,hdi⟩ := exists_smooth_inverse_shrink a (1,0) ha has' A hA''
  rw [hI] at hdf hdi
  exact ⟨K,hK,d,hd,fun q hq ↦ (hda hq).trans (heq (hdsub hq).1),hdf,hdi⟩

#print axioms exists_chartSliceProduct_smoothOn
#print axioms exists_chartSliceLocalSmoothProduct
end Slice

section Level
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)
local notation "Z" => {x : M // μ x = 0}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))

/-- The actual level action admits this genuine smooth local product in
the unchanged literal regular-fiber atlas. -/
theorem exists_regularZeroSliceLocalSmoothProduct
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
    let a := regularZeroSmoothAction ψ η μ h hr
    ∃ K : Submodule ℝ Q, IsCompl (orbitLinear a p).range K ∧
      ∃ e : OpenPartialHomeomorph (G × K) Z, (1,0) ∈ e.source ∧
        EqOn e (chartSliceProduct a p K) e.source ∧
        ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,Q) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ,Q) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ e.symm e.target := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  exact exists_chartSliceLocalSmoothProduct (regularZeroSmoothAction ψ η μ h hr) p
    (regularZeroSmoothAction_orbit_injective ψ η μ h hr p)

#print axioms exists_regularZeroSliceLocalSmoothProduct
end Level

end CannasHarness.Smooth.Ch23ProperSlice
