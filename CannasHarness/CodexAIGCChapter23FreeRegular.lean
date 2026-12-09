import CannasHarness.CodexAIGCChapter23NativeOrbitConstantRank
import CannasHarness.CodexAIGCChapter23SmoothFiberChart
import Mathlib.Analysis.Calculus.MeanValue

/-! Cannas da Silva §23.2 PDF150:b005, PDF151:b005–009, §23.3 PDF153:b004:
pointwise freeness forces injectivity of the native ambient orbit
differential and hence regularity of the actual moment value. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23MomentImage

-- Local version of the V171 projected product calculation (the original
-- helper is private); the map need only be smooth on its actual chart domain.
private theorem projected_rank_patch {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (g : E → F) (x : E) (s : Set E) (hs : IsOpen s) (hx : x ∈ s)
    (hg : ContDiffOn ℝ ∞ g s) (hr : Function.Surjective (fderiv ℝ g x)) :
    let L := fderiv ℝ g x
    ∃ d : OpenPartialHomeomorph E (F × L.ker),
      x ∈ d.source ∧ d.source ⊆ s ∧ d x = (g x, 0) ∧
      (∀ u, (d u).1 = g u) ∧
      ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target := by
  dsimp only
  let L := fderiv ℝ g x
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have htop : L.range = ⊤ := LinearMap.range_eq_top.mpr hr
  have hstrict : HasStrictFDerivAt g L x := ((hg x hx).contDiffAt (hs.mem_nhds hx)).hasStrictFDerivAt (by simp)
  let hker : L.ker.ClosedComplemented := L.ker_closedComplemented_of_finiteDimensional_range
  let P := HasStrictFDerivAt.implicitFunctionDataOfComplemented g L hstrict htop hker
  let d := hstrict.implicitToOpenPartialHomeomorphOfComplemented g L htop hker
  have he (u : E) : d u = (g u, Classical.choose hker (u - x)) :=
    hstrict.implicitToOpenPartialHomeomorphOfComplemented_apply htop hker u
  have hd : ContDiffOn ℝ ∞ d s := by
    have hsmooth : ContDiffOn ℝ ∞ (fun u : E ↦ Classical.choose hker (u - x)) s :=
      (Classical.choose hker).contDiff.comp_contDiffOn ((contDiff_id.sub contDiff_const).contDiffOn)
    exact (hg.prodMk hsmooth).congr (fun _ _ ↦ he _)
  have hDF : ContinuousOn (fderiv ℝ (d : E → F × L.ker)) s := by
    intro y hy
    exact (((hd y hy).contDiffAt (hs.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  let OK : Set (E →L[ℝ] F × L.ker) := range
    (fun A : E ≃L[ℝ] F × L.ker ↦ (A : E →L[ℝ] F × L.ker))
  have hOK : IsOpen OK := ContinuousLinearEquiv.isOpen
  have hEq : ∃ A : E ≃L[ℝ] F × L.ker, (A : E →L[ℝ] F × L.ker) = fderiv ℝ d x := by
    refine ⟨L.equivProdOfSurjectiveOfIsCompl P.rightDeriv htop P.range_rightDeriv P.isCompl_ker, ?_⟩
    exact P.hasStrictFDerivAt.hasFDerivAt.fderiv.symm
  let U := s ∩ (fderiv ℝ (d : E → F × L.ker)) ⁻¹' OK
  have hU : IsOpen U := hDF.isOpen_inter_preimage hs hOK
  have hxU : x ∈ U := ⟨hx,hEq⟩
  let e := d.restrOpen U hU
  have hxs : x ∈ e.source :=
    ⟨hstrict.mem_implicitToOpenPartialHomeomorphOfComplemented_source htop hker,hxU⟩
  have hsub : e.source ⊆ s := fun _ hy ↦ hy.2.1
  refine ⟨e,hxs,hsub,hstrict.implicitToOpenPartialHomeomorphOfComplemented_self htop hker,
    fun y ↦ congrArg Prod.fst (he y), hd.mono hsub,?_⟩
  intro z hz
  have hzs := e.map_target hz
  have hzd : e.symm z ∈ s := hsub hzs
  obtain ⟨A,hA⟩ := hzs.2.2
  have hAt := (hd _ hzd).contDiffAt (hs.mem_nhds hzd)
  have hder : HasFDerivAt e (A : E →L[ℝ] F × L.ker) (e.symm z) := by
    change (A : E →L[ℝ] F × L.ker) = fderiv ℝ (d : E → F × L.ker) (e.symm z) at hA
    change HasFDerivAt (d : E → F × L.ker) (A : E →L[ℝ] F × L.ker) (e.symm z)
    rw [hA]
    exact hAt.differentiableAt (by simp) |>.hasFDerivAt
  exact (e.contDiffAt_symm hz hder hAt).contDiffWithinAt

section ConstantRank
variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The projected local product and the mean value theorem imply that
a smooth injective map of constant differential rank on an open set
has injective derivative. No immersion theorem is assumed. -/
theorem fderiv_injective_of_injOn_constRank (f : D → E) {s : Set D} (hs : IsOpen s)
    (x : D) (hx : x ∈ s) (hf : ContDiffOn ℝ ∞ f s) (hinj : InjOn f s)
    (hrank : ∀ y ∈ s, Module.finrank ℝ (fderiv ℝ f y).range =
      Module.finrank ℝ (fderiv ℝ f x).range) :
    Function.Injective (fderiv ℝ f x) := by
  letI : CompleteSpace D := FiniteDimensional.complete ℝ D
  let T := fderiv ℝ f x
  let R := T.range
  obtain ⟨P,_,hP,hker⟩ := exists_rangeProjection_preserves_kernel T
  let g : D → R := P ∘ f
  let L := fderiv ℝ g x
  let K := L.ker
  have hg : ContDiffOn ℝ ∞ g s := P.contDiff.comp_contDiffOn hf
  have hdf (y : D) (hy : y ∈ s) : fderiv ℝ g y = P.comp (fderiv ℝ f y) := by
    have hh := fderiv_comp y P.differentiableAt
      (((hf y hy).contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp))
    rw [P.fderiv] at hh
    exact hh
  have hL : Function.Surjective L := by
    change Function.Surjective (fderiv ℝ g x)
    rw [hdf x hx]
    exact hP
  obtain ⟨e,hex,hsub,he0,hfst,hF,hI⟩ := projected_rank_patch g x s hs hx hg hL
  have heD : e.MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,R × K) :=
    ⟨hF.contMDiffOn.mdifferentiableOn (by simp),hI.contMDiffOn.mdifferentiableOn (by simp)⟩
  have hsur (y : D) (hy : y ∈ e.source) : Function.Surjective (fderiv ℝ g y) := by
    let Eder : D ≃L[ℝ] R × K := heD.mfderiv hy
    have he' : fderiv ℝ (e : D → R × K) y = Eder.toContinuousLinearMap :=
      (mfderiv_eq_fderiv (f := (e : D → R × K))).symm
    have hh := fderiv_comp y (ContinuousLinearMap.fst ℝ R K).differentiableAt
      (((hF y hy).contDiffAt (e.open_source.mem_nhds hy)).differentiableAt (by simp))
    rw [(ContinuousLinearMap.fst ℝ R K).fderiv,he'] at hh
    have hG : (ContinuousLinearMap.fst ℝ R K) ∘ (e : D → R × K) = g := funext hfst
    rw [hG] at hh
    intro v
    refine ⟨Eder.symm (v,0),?_⟩
    rw [hh]
    change (Eder (Eder.symm (v,0))).1 = v
    rw [Eder.apply_symm_apply]
  have hk (y : D) (hy : y ∈ e.source) :
      (fderiv ℝ g y).ker = (fderiv ℝ f y).ker := by
    have hy' := hsub hy
    have hv := hsur y hy
    rw [hdf y hy'] at hv ⊢
    exact hker _ (hrank y hy') hv
  let j : K → R × K := fun z ↦ (g x,z)
  have hjF : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have hz : j 0 ∈ e.target := by
    change (g x,(0 : K)) ∈ e.target
    rw [← he0]
    exact e.map_source hex
  have hdOpen : IsOpen (j ⁻¹' e.target) := e.open_target.preimage hjF.continuous
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hdOpen (0 : K) hz
  let W := Metric.ball (0 : K) r
  have h0 : (0 : K) ∈ W := Metric.mem_ball_self hr
  let a : K → D := e.symm ∘ j
  let b : K → E := f ∘ a
  have has (z : K) (hz : z ∈ W) : a z ∈ e.source := e.map_target (hball hz)
  have ha (z : K) (hz : z ∈ W) : DifferentiableAt ℝ a z :=
    (((hI _ (hball hz)).contDiffAt (e.open_target.mem_nhds (hball hz))).differentiableAt
      (by simp)).comp z (hjF.contDiffAt.differentiableAt (by simp))
  have hb (z : K) (hz : z ∈ W) : DifferentiableAt ℝ b z :=
    (((hf _ (hsub (has z hz))).contDiffAt (hs.mem_nhds (hsub (has z hz)))).differentiableAt
      (by simp)).comp z (ha z hz)
  have hga (z : K) (hz : z ∈ W) : g (a z) = g x := by
    have h := congrArg Prod.fst (e.right_inv (hball hz))
    change (e (a z)).1 = g x at h
    rwa [hfst] at h
  have hb0 (z : K) (hz : z ∈ W) : fderiv ℝ b z = 0 := by
    have hdg := fderiv_comp z
      (((hg _ (hsub (has z hz))).contDiffAt (hs.mem_nhds (hsub (has z hz)))).differentiableAt (by simp))
      (ha z hz)
    have hev : g ∘ a =ᶠ[𝓝 z] (fun _ : K ↦ g x) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) hga
    rw [hev.fderiv_eq, fderiv_const_apply] at hdg
    change (0 : K →L[ℝ] R) = (fderiv ℝ g (a z)).comp (fderiv ℝ a z) at hdg
    have hdf' := fderiv_comp z
      (((hf _ (hsub (has z hz))).contDiffAt (hs.mem_nhds (hsub (has z hz)))).differentiableAt (by simp))
      (ha z hz)
    change fderiv ℝ b z = _ at hdf'
    rw [hdf']
    apply ContinuousLinearMap.ext
    intro v
    have hv : fderiv ℝ a z v ∈ (fderiv ℝ g (a z)).ker :=
      (congrArg (fun C : K →L[ℝ] R ↦ C v) hdg).symm
    rw [hk (a z) (has z hz)] at hv
    exact hv
  have hconst (z : K) (hz : z ∈ W) : b z = b 0 := by
    apply (convex_ball (0 : K) r).is_const_of_fderivWithin_eq_zero
      (fun w hw ↦ (hb w hw).differentiableWithinAt) _ hz h0
    intro w hw
    rw [fderivWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hw),hb0 w hw]
  have ha0 : fderiv ℝ a 0 = 0 := by
    have hEq : a =ᶠ[𝓝 (0 : K)] (fun _ ↦ a 0) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds h0) fun z hz ↦
        hinj (hsub (has z hz)) (hsub (has 0 h0)) (hconst z hz)
    rw [hEq.fderiv_eq,fderiv_const_apply]
  let Bder : (R × K) ≃L[ℝ] D := heD.symm.mfderiv hz
  have hB : fderiv ℝ (e.symm : R × K → D) (j 0) = Bder.toContinuousLinearMap :=
    (mfderiv_eq_fderiv (f := (e.symm : R × K → D))).symm
  have hj : fderiv ℝ j 0 =
      (0 : K →L[ℝ] R).prod (ContinuousLinearMap.id ℝ K) := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (g x) (0 : K)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : K))
    exact h.fderiv
  have hA := fderiv_comp (0 : K)
    (((hI _ hz).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp))
    (hjF.contDiffAt.differentiableAt (by simp))
  change fderiv ℝ a 0 = _ at hA
  rw [ha0, hB, hj] at hA
  have hk0 : ∀ v : K, v = 0 := by
    intro v
    have hm : Bder (0,v) = 0 := (congrArg (fun C : K →L[ℝ] D ↦ C v) hA).symm
    have hv := Bder.injective (hm.trans Bder.map_zero.symm)
    exact congrArg Prod.snd hv
  change Function.Injective T.toLinearMap
  apply LinearMap.ker_eq_bot.mp
  change (fderiv ℝ f x).ker = ⊥
  rw [← hk x hex]
  ext v
  constructor
  · intro hv
    exact (Submodule.mem_bot ℝ).mpr (congrArg Subtype.val (hk0 ⟨v,hv⟩))
  · intro hv
    rw [(Submodule.mem_bot ℝ).mp hv]
    exact Submodule.zero_mem _

#print axioms fderiv_injective_of_injOn_constRank
end ConstantRank

section NativeOrbit
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Freeness at a point gives actual injectivity of the differential
of its ambient orbit at the identity. It does not assume regularity. -/
theorem nativeOrbitDifferential_injective_of_free (ψ : SmoothAction D G E M) (p : M)
    (hfree : ∀ g : G, ψ.action g p = p → g = 1) :
    Function.Injective (orbitLinear ψ p) := by
  let c := chartAt E p
  let d := chartAt D (1 : G)
  let o : G → M := fun g ↦ ψ.action g p
  let a : G → E := c ∘ o
  let f : D → E := a ∘ d.symm
  let x := d (1 : G)
  let U := d.target ∩ (o ∘ d.symm) ⁻¹' c.source
  have ho : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ o :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hd := mem_chart_source D (1 : G)
  have hx : x ∈ d.target := d.map_source hd
  have hdx : d.symm x = (1 : G) := d.left_inv hd
  have hox : o (d.symm x) = p := (congrArg o hdx).trans (ψ.one p)
  have hc := mem_chart_source E p
  have hxU : x ∈ U := by
    refine ⟨hx,?_⟩
    change o (d.symm x) ∈ c.source
    rwa [hox]
  have hdc : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ d.symm d.target := contMDiffOn_chart_symm
  have hcc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source := contMDiffOn_chart
  have hmid : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (o ∘ d.symm) d.target :=
    ho.comp_contMDiffOn hdc
  have hU : IsOpen U := hmid.continuousOn.isOpen_inter_preimage d.open_target c.open_source
  have hf : ContDiffOn ℝ ∞ f U :=
    (hcc.comp (hmid.mono inter_subset_left) (fun _ hy ↦ hy.2)).contDiffOn
  have hoj := nativeOrbitMap_injective_of_free ψ p hfree
  have hfinj : InjOn f U := by
    intro y hy z hz hyz
    exact d.symm.injOn hy.1 hz.1 (hoj (c.injOn hy.2 hz.2 hyz))
  have hdd : d.MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,D) := mdifferentiable_chart (1 : G)
  have hcd : c.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart p
  let T (y : D) (hy : y ∈ d.target) : D ≃L[ℝ] D := hdd.symm.mfderiv hy
  let L (h : G) : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) a h
  have hchain (y : D) (hy : y ∈ U) :
      fderiv ℝ f y = (L (d.symm y)).comp (T y hy.1).toContinuousLinearMap := by
    have ha := (hcd.mdifferentiableAt hy.2).comp (d.symm y) (ho.mdifferentiableAt (by simp))
    have hh := mfderiv_comp y ha (hdd.mdifferentiableAt_symm hy.1)
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have hr (y : D) (hy : y ∈ U) : (fderiv ℝ f y).range = (L (d.symm y)).range := by
    rw [hchain y hy]
    change ((L (d.symm y)).toLinearMap.comp (T y hy.1).toLinearEquiv.toLinearMap).range =
      (L (d.symm y)).range
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  have hrank (y : D) (hy : y ∈ U) :
      Module.finrank ℝ (fderiv ℝ f y).range = Module.finrank ℝ (fderiv ℝ f x).range := by
    rw [hr y hy, hr x hxU, hdx]
    exact nativeOrbitInChart_constantRank ψ p (d.symm y) hy.2
  have hfd := fderiv_injective_of_injOn_constRank f hU x hxU hf hfinj hrank
  have hxchain := hchain x hxU
  rw [hdx] at hxchain
  have hLi : Function.Injective (L 1) := by
    intro u v huv
    let A := T x hxU.1
    have h1 : (fderiv ℝ f x) (A.symm u) = L 1 u := by
      rw [hxchain]
      change L 1 (A (A.symm u)) = _
      rw [A.apply_symm_apply]
    have h2 : (fderiv ℝ f x) (A.symm v) = L 1 v := by
      rw [hxchain]
      change L 1 (A (A.symm v)) = _
      rw [A.apply_symm_apply]
    exact A.symm.injective (hfd (h1.trans (huv.trans h2.symm)))
  have ho₁ : o (1 : G) ∈ c.source := by
    change ψ.action 1 p ∈ c.source
    rwa [ψ.one]
  have hh := mfderiv_comp (1 : G) (hcd.mdifferentiableAt ho₁)
    (ho.mdifferentiableAt (by simp))
  intro u v huv
  apply hLi
  have hu := congrArg (fun T : D →L[ℝ] E ↦ T u) hh
  have hv := congrArg (fun T : D →L[ℝ] E ↦ T v) hh
  exact hu.trans ((congrArg (fun w : E ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (o 1) w) huv).trans hv.symm)

/-- Pointwise freeness makes the actual ambient moment derivative
surjective, without assuming a manifold structure on the level. -/
theorem momentLinear_surjective_of_free (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ η μ) (p : M)
    (hfree : ∀ g : G, ψ.action g p = p → g = 1) :
    Function.Surjective (momentLinear (E := E) μ p) :=
  (moment_surjective_iff_orbit_injective ψ η μ h p).mpr
    (nativeOrbitDifferential_injective_of_free ψ p hfree)

/-- Exact freeness-to-regularity implication on the literal zero fiber. -/
theorem momentZero_regular_of_free (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ η μ)
    (hfree : ∀ (p : {x : M // μ x = 0}) (g : G), ψ.action g p.val = p.val → g = 1) :
    ∀ p : {x : M // μ x = 0},
      Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val) :=
  fun p ↦ momentLinear_surjective_of_free ψ η μ h p.val (hfree p)

#print axioms nativeOrbitDifferential_injective_of_free
#print axioms momentLinear_surjective_of_free
#print axioms momentZero_regular_of_free
end NativeOrbit
end CannasHarness.Smooth.Ch23MomentImage
