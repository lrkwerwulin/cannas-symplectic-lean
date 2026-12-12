import CannasHarness.Chapter28ActualAssociatedSmoothAtlas

/-! Preserve the uniform genuinely smooth reduced-product inverse when
constructing the small invariant actual-H associated tube. It is a
stronger output, not an assumption hidden in a topological tube. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Smooth
open CannasHarness.NativeInvariantNeighborhood
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitSliceProductInverse
open CannasHarness.Chapter28ActualNormalStabilizerAction
open CannasHarness.Chapter28ActualSliceNoExtraIntersections
open CannasHarness.Chapter28SectionSaturationOpenMap
open CannasHarness.Chapter28ActualAssociatedStabilizerAction
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)

/-- A uniform native reduced product inverse for the exact normal domain.
The full G×normal quotient projection is NOT incorrectly an inverse. -/
structure UniformOrbitProduct {ψ : SmoothAction D G E M} {p : M}
    {L N : Submodule ℝ E} {C : ActualStabilizerTransverseChart ψ p L N}
    (T : ActualTopologicalAssociatedTube ψ p C) where
  factorization : ActualOrbitLocalFactorization ψ p
  product : OpenPartialHomeomorph (factorization.parameter × N) M
  source_subset : product.source ⊆ factorization.parameterDomain ×ˢ T.normalDomain
  actual_formula : EqOn product (actualOrbitSliceProduct ψ p C factorization) product.source
  smooth : ContMDiffOn 𝓘(ℝ,factorization.parameter × N) I ∞ product product.source
  inverse_smooth : ContMDiffOn I 𝓘(ℝ,factorization.parameter × N) ∞ product.symm product.target
  uniform_source : ∀ v ∈ T.normalDomain, (factorization.center,v) ∈ product.source

/-- Genuine constructed small invariant tube retaining uniform local
smooth products. Reuses the already checked exact H-fiber and IFT results. -/
theorem exists_actual_uniform_associated_subtube
    (ψ : SmoothAction D G E M) (p : M) {L N : Submodule ℝ E}
    (C : ActualStabilizerTransverseChart ψ p L N)
    (T0 : ActualTopologicalAssociatedTube ψ p C)
    (hL : L = (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range) :
    ∃ T : ActualTopologicalAssociatedTube ψ p C,
      T.normalDomain ⊆ T0.normalDomain ∧ T.neighborhood ⊆ T0.neighborhood ∧
        Nonempty (UniformOrbitProduct T) := by
  let H := ↥(ψ.stabilizer p)
  letI : MulAction H N := normalAction ψ p C
  letI : MulAction G M := ψ.toMulAction
  haveI : ContinuousSMul G M := ⟨ψ.smooth.continuous⟩
  have hCont : Continuous (fun z : H × N ↦ z.1 • z.2) := normalAction_continuous ψ p C
  let V := T0.normalDomain
  have hVo : IsOpen V := T0.normal_open
  have hV0 : (0 : N) ∈ V := T0.normal_zero
  have hVT : V ⊆ {v : N | v.val ∈ C.chart.target} := T0.normal_subset
  have hFib (g k : G) (v w : N) (hv : v ∈ V) (hw : w ∈ V) :
      ψ.action g (C.chart.symm v.val) = ψ.action k (C.chart.symm w.val) ↔
        ∃ h : H, g = k*h.val ∧ w = h • v := by
    let v' : T0.normalDomain := ⟨v,hv⟩
    let w' : T0.normalDomain := ⟨w,hw⟩
    constructor
    · intro he
      have hq : Quotient.mk T0.relation (g,v') = Quotient.mk T0.relation (k,w') := by
        apply T0.identification.injective
        apply Subtype.ext
        exact (T0.identification_actual g v').trans (he.trans (T0.identification_actual k w').symm)
      exact (T0.relation_exact g k v' w').mp (Quotient.exact hq)
    · intro hh
      have hq : Quotient.mk T0.relation (g,v') = Quotient.mk T0.relation (k,w') :=
        Quotient.sound ((T0.relation_exact g k v' w').mpr hh)
      exact (T0.identification_actual g v').symm.trans
        ((congrArg (fun q ↦ (T0.identification q).val) hq).trans (T0.identification_actual k w'))
  obtain ⟨Q⟩ := exists_actual_original_orbit_local_factorization ψ p
  obtain ⟨d0,hd0,hdSub0,hdEq0,hdS0,hdI0⟩ := exists_actual_orbit_slice_product_inverse ψ p C Q hL
  obtain ⟨A,V0,hAo,hV0o,hAc,hV00,hBox⟩ := isOpen_prod_iff.mp d0.open_source Q.center (0 : N) hd0
  let Z := invariantCore (G := H) (V ∩ V0)
  have hZo : IsOpen Z := isOpen_invariantCore hCont (hVo.inter hV0o)
  have hZ0 : (0 : N) ∈ Z := by
    intro h
    rw [normalAction_zero ψ p C]
    exact ⟨hV0,hV00⟩
  have hZSub : Z ⊆ V ∩ V0 := invariantCore_subset (V ∩ V0)
  have hZT : Z ⊆ {v : N | v.val ∈ C.chart.target} := fun _ hz ↦ hVT (hZSub hz).1
  have hZI (h : H) (v : N) : h • v ∈ Z ↔ v ∈ Z := smul_mem_invariantCore_iff (V ∩ V0) h v
  let d := d0.restrOpen (univ ×ˢ Z) (isOpen_univ.prod hZo)
  have hdV : d.source ⊆ Q.parameterDomain ×ˢ Z := fun _ hx ↦ ⟨(hdSub0 hx.1).1,hx.2.2⟩
  have hdEq : EqOn d (actualOrbitSliceProduct ψ p C Q) d.source := fun _ hx ↦ hdEq0 hx.1
  have hUniform (v : N) (hv : v ∈ Z) : (Q.center,v) ∈ d.source :=
    ⟨hBox (show (Q.center,v) ∈ A ×ˢ V0 from ⟨hAc,(hZSub hv).2⟩),⟨mem_univ _,hv⟩⟩
  have hdS : ContMDiffOn 𝓘(ℝ,Q.parameter × N) I ∞ d d.source :=
    hdS0.mono (fun _ hx ↦ hx.1)
  have hdI : ContMDiffOn I 𝓘(ℝ,Q.parameter × N) ∞ d.symm d.target :=
    hdI0.mono (fun _ hx ↦ hx.1)
  let σ : N → M := fun v ↦ C.chart.symm v.val
  let F : G × Z → M := fun z ↦ ψ.action z.1 (σ z.2.val)
  have hσ : Continuous (fun v : Z ↦ σ v.val) := (C.slice_smooth.mono hZT).continuousOn.restrict
  have hFC : Continuous F := ψ.smooth.continuous.comp (continuous_fst.prodMk (hσ.comp continuous_snd))
  have hsAt : ContinuousAt Q.sectionMap Q.center :=
    ((Q.section_smooth Q.center Q.parameters_center).contMDiffAt
      (Q.parameters_open.mem_nhds Q.parameters_center)).continuousAt
  have hFO : IsOpenMap F := isOpenMap_section_saturation Q.sectionMap σ Q.center hsAt Q.section_center Z hZo d
    hUniform hdEq
  let hAction : MulAction H (G × Z) := associatedAction ψ p C Z hZI
  letI : MulAction H (G × Z) := hAction
  let r : Setoid (G × Z) := MulAction.orbitRel H (G × Z)
  have hRel (x y : G × Z) : r x y ↔ F x = F y :=
    (associatedAction_orbit_relation ψ p C Z hZI x.1 y.1 x.2 y.2).trans
      (hFib x.1 y.1 x.2.val y.2.val (hZSub x.2.property).1 (hZSub y.2.property).1).symm
  let U : Set M := range F
  let qh : Quotient r ≃ₜ Quotient (Setoid.ker F) := Homeomorph.Quotient.congrRight hRel
  let e : Quotient r ≃ₜ U := qh.trans (Homeomorph.quotientKerEquivRange (hFO.isStrictMap hFC))
  have heActual (g : G) (v : Z) : (e (Quotient.mk r (g,v))).val = F (g,v) := rfl
  have hpU : p ∈ U := by
    refine ⟨(1,⟨0,hZ0⟩),?_⟩
    change ψ.action 1 (C.chart.symm 0) = p
    rw [ψ.one,C.inverse_center]
  have hUI (g : G) (q : M) (hq : q ∈ U) : ψ.action g q ∈ U := by
    obtain ⟨⟨k,v⟩,rfl⟩ := hq
    exact ⟨(g*k,v),ψ.mul g k (σ v.val)⟩
  let T : ActualTopologicalAssociatedTube ψ p C := {
    normalDomain := Z
    normal_open := hZo
    normal_zero := hZ0
    normal_subset := hZT
    normal_invariant := hZI
    associated_action := hAction
    associated_action_continuous := associatedAction_continuous ψ p C Z hZI
    relation := r
    relation_is_actual_orbit := rfl
    relation_exact := associatedAction_orbit_relation ψ p C Z hZI
    neighborhood := U
    neighborhood_open := hFO.isOpen_range
    center_mem := hpU
    neighborhood_invariant := hUI
    identification := e
    identification_actual := heActual
    identification_equivariant := fun a g v ↦ ψ.mul a g (σ v.val) }
  have hNsub : T.normalDomain ⊆ T0.normalDomain := fun _ hv ↦ (hZSub hv).1
  have hUsub : T.neighborhood ⊆ T0.neighborhood := by
    rintro x ⟨⟨g,v⟩,rfl⟩
    let v' : T0.normalDomain := ⟨v.val,hNsub v.property⟩
    have hMem := (T0.identification (Quotient.mk T0.relation (g,v'))).property
    rw [T0.identification_actual] at hMem
    exact hMem
  exact ⟨T,hNsub,hUsub,⟨{
    factorization := Q
    product := d
    source_subset := hdV
    actual_formula := hdEq
    smooth := hdS
    inverse_smooth := hdI
    uniform_source := hUniform }⟩⟩

/-- Starting only from the accepted actual transverse chart, construct a
small invariant quotient tube AND its uniform smooth-product witness. -/
theorem exists_actual_uniform_associated_tube
    (ψ : SmoothAction D G E M) (p : M) {L N : Submodule ℝ E}
    (C : ActualStabilizerTransverseChart ψ p L N)
    (hL : L = (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range) :
    ∃ T : ActualTopologicalAssociatedTube ψ p C, Nonempty (UniformOrbitProduct T) := by
  obtain ⟨T0⟩ := exists_actual_topological_associated_tube ψ p C hL
  obtain ⟨T,_,_,hR⟩ := exists_actual_uniform_associated_subtube ψ p C T0 hL
  exact ⟨T,hR⟩

end CannasHarness.Chapter28UniformAssociatedOrbitTube
