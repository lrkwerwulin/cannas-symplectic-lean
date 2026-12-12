import CannasHarness.CodexAIGCChapter01Manifold

/-! Narrow fresh reconstruction of the historical point-local general
exterior naturality proof, plus actual native chart exterior calculus.
No Chern/principal/cotangent machinery or original credit is imported. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology
namespace CannasHarness.Smooth.Ch16LocalExteriorCalculus
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] {k : ℕ}
/-- Point-local exterior derivative naturality; no smoothness away from the open patch. -/
theorem exteriorDerivative_pullback_onOpen (f : M → N) {S : Set M} (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f S)
    (A : Form F N k) (hA : A.IsSmooth) (p : M) (hpS : p ∈ S) :
    Form.exteriorDerivative (Form.pullback f A) p =
      (Form.exteriorDerivative A (f p)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p) := by
  let c := chartAt E p
  let q := f p
  let e := chartAt F q
  let y := c p
  let u : E → N := f ∘ c.symm
  let l : E → F := e ∘ u
  have hp : p ∈ c.source := mem_chart_source E p
  have hy : y ∈ c.target := c.map_source hp
  have hq : q ∈ e.source := mem_chart_source F q
  have hu0 : u y = q := congrArg f (c.left_inv hp)
  have hk0 : l y = e q := congrArg e hu0
  have hcAt (z : E) (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) z hz).contMDiffAt (c.open_target.mem_nhds hz)
  have hfAt (x : M) (hx : x ∈ S) := (hf x hx).contMDiffAt (hS.mem_nhds hx)
  have hyS : c.symm y ∈ S := c.left_inv hp ▸ hpS
  have huAt (z : E) (hz : z ∈ c.target) (hzS : c.symm z ∈ S) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ u z :=
    (hfAt _ hzS).comp z (hcAt z hz)
  have heAt (z : N) (hz : z ∈ e.source) : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e z :=
    (contMDiffOn_chart (I := 𝓘(ℝ,F)) z hz).contMDiffAt (e.open_source.mem_nhds hz)
  have heiAt (w : F) (hw : w ∈ e.target) : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e.symm w :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,F)) w hw).contMDiffAt (e.open_target.mem_nhds hw)
  have hkAt (z : E) (hz : z ∈ c.target) (hzS : c.symm z ∈ S) (huz : u z ∈ e.source) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ l z :=
    (heAt (u z) huz).comp z (huAt z hz hzS)
  have huy : u y ∈ e.source := hu0 ▸ hq
  have hkAt' : ContDiffAt ℝ ∞ l y := (hkAt y hy hyS huy).contDiffAt
  let a := Form.inChart A q
  let ac := Form.inChart (Form.pullback (E := E) (F := F) f A) p
  have hac : ac =ᶠ[𝓝 y] (fun z => (a (l z)).compContinuousLinearMap (fderiv ℝ l z)) := by
    have hnear : ∀ᶠ z in 𝓝 y, (z ∈ c.target ∧ c.symm z ∈ S) ∧ u z ∈ e.source :=
      ((show ∀ᶠ z in 𝓝 y, z ∈ c.target from c.open_target.mem_nhds hy).and
        ((hcAt y hy).continuousAt.preimage_mem_nhds (hS.mem_nhds hyS))).and
        ((huAt y hy hyS).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds huy))
    filter_upwards [hnear] with z hz
    have huz : u z ∈ e.source := hz.2
    have hik : e.symm ∘ l =ᶠ[𝓝 z] u := by
      filter_upwards [(huAt z hz.1.1 hz.1.2).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds huz)] with w hw
      exact e.left_inv hw
    have hdik := hik.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,F))
    rw [mfderiv_comp z ((heiAt (l z) (e.map_source huz)).mdifferentiableAt (by simp))
      ((hkAt z hz.1.1 hz.1.2 huz).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, mfderiv_comp z ((hfAt _ hz.1.2).mdifferentiableAt (by simp))
        ((hcAt z hz.1.1).mdifferentiableAt (by simp))] at hdik
    apply ContinuousAlternatingMap.ext
    intro v
    change (A (u z))
        (fun i ↦ (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f (c.symm z)) ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm z) (v i))) =
      (A (e.symm (l z))) (fun i ↦ (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) e.symm (l z)) (fderiv ℝ l z (v i)))
    have hp' : e.symm (l z) = u z := e.left_inv huz
    have hvec := congrArg (fun L : E →L[ℝ] F => fun i ↦ L (v i)) hdik
    exact (congrArg₂ (fun pt : N ↦ fun vs : Fin k → F ↦ A pt vs) hp' hvec).symm
  have haAt : DifferentiableAt ℝ a (l y) := by
    rw [hk0]
    exact ((hA q _ (e.map_source hq)).contDiffAt
      (e.open_target.mem_nhds (e.map_source hq))).differentiableAt (by simp)
  have hkAt2 : ContDiffAt ℝ 2 l y := hkAt'.of_le (by change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω); exact WithTop.coe_le_coe.mpr le_top)
  have hnat := extDeriv_pullback haAt hkAt2 (by simp)
  have hcx : extDerivWithin ac c.target y = extDeriv ac y := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
  have hex : extDerivWithin a e.target (e q) = extDeriv a (e q) := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source hq))]
  have hfinal : extDerivWithin ac c.target y =
      (extDerivWithin a e.target (e q)).compContinuousLinearMap (fderiv ℝ l y) := by
    rw [hcx, hac.extDeriv_eq, hnat, hk0, hex]
  have hdchart : (fderiv ℝ l y).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p) =
      (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) e q).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p) := by
    have hcSmooth : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c p :=
      (contMDiffOn_chart (I := 𝓘(ℝ,E)) p hp).contMDiffAt (c.open_source.mem_nhds hp)
    have hcDiff := hcSmooth.mdifferentiableAt (by simp)
    have hEq : l ∘ c =ᶠ[𝓝 p] (e ∘ f) :=
      Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hp) (fun x hx => by
        change e (f (c.symm (c x))) = e (f x)
        rw [c.left_inv hx])
    have hder := hEq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,F))
    rw [mfderiv_comp (f := (c : M → E)) p ((hkAt y hy hyS huy).mdifferentiableAt (by simp)) hcDiff,
      mfderiv_eq_fderiv] at hder
    have hright := mfderiv_comp (g := (e : N → F)) (f := f) p
      ((heAt q hq).mdifferentiableAt (by simp))
      ((hfAt _ hpS).mdifferentiableAt (by simp))
    exact hder.trans hright
  change (extDerivWithin ac c.target y).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p) = _
  rw [hfinal]
  apply ContinuousAlternatingMap.ext
  intro v
  change (extDerivWithin a e.target (e q))
    (fun i => ((fderiv ℝ l y).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p)) (v i)) =
    (extDerivWithin a e.target (e q))
      (fun i => ((mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) e q).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)) (v i))
  exact congrArg (fun L : E →L[ℝ] F => (extDerivWithin a e.target (e q)) (fun i => L (v i))) hdchart





#print axioms exteriorDerivative_pullback_onOpen
/-- Actual chart coefficients on a normed model. -/
theorem inChart_model (A : Form E E k) (p : E) : Form.inChart A p = A := by
  funext z
  unfold Form.inChart Form.pullback
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
  change (A z).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) z) = A z
  rw [mfderiv_id]
  ext v
  rfl

/-- Native exterior derivative on the model is the true normed-space operator. -/
theorem exteriorDerivative_model (A : Form E E k) (x : E) :
    Form.exteriorDerivative A x = extDeriv A x := by
  unfold Form.exteriorDerivative
  rw [inChart_model,chartAt_self_eq]
  change (extDerivWithin A univ x).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) x) = _
  rw [extDerivWithin_univ,mfderiv_id]
  ext v
  rfl

/-- Smooth native forms have the genuine coordinate exterior derivative. -/
theorem exteriorDerivative_inChart (A : Form E M k) (hA : A.IsSmooth)
    (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    Form.inChart (Form.exteriorDerivative A) p y =
      extDerivWithin (Form.inChart A p) (chartAt E p).target y := by
  have he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm (chartAt E p).target :=
    contMDiffOn_chart_symm
  have h := exteriorDerivative_pullback_onOpen (chartAt E p).symm
    (chartAt E p).open_target he A hA y hy
  rw [exteriorDerivative_model] at h
  unfold extDerivWithin
  rw [fderivWithin_of_mem_nhds ((chartAt E p).open_target.mem_nhds hy)]
  exact h.symm

/-- No overlap premise: actual smooth exterior derivative. -/
theorem exteriorDerivative_isSmooth (A : Form E M k) (hA : A.IsSmooth) :
    (Form.exteriorDerivative A).IsSmooth := by
  intro p
  let s := (chartAt E p).target
  let L : (E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) →L[ℝ] (E [⋀^Fin (k+1)]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
  have hD : ContDiffOn ℝ ∞ (extDerivWithin (Form.inChart A p) s) s :=
    L.contDiff.comp_contDiffOn
      ((hA p).fderivWithin (chartAt E p).open_target.uniqueDiffOn (by rw [ENat.coe_top_add_one]))
  exact hD.congr (fun y hy => exteriorDerivative_inChart A hA p y hy)

/-- Actual native exact forms are closed, from symmetric second derivative. -/
theorem exteriorDerivative_isClosed (A : Form E M k) (hA : A.IsSmooth) :
    (Form.exteriorDerivative A).IsClosed := by
  intro p y hy
  rw [extDerivWithin_congr' (fun z hz => exteriorDerivative_inChart A hA p z hz) hy]
  apply extDerivWithin_extDerivWithin_apply (hA p y hy)
  · rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  · exact (chartAt E p).open_target.uniqueDiffOn
  · exact subset_closure ((chartAt E p).open_target.interior_eq.symm ▸ hy)
  · exact hy

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Scalar multiplication preserves genuine chart smoothness and closedness. -/
theorem smul_smooth_closed (a : ℝ) (A : Form E M k) (hA : A.IsSmooth) (hc : A.IsClosed) :
    (a • A).IsSmooth ∧ (a • A).IsClosed := by
  have heq (p : M) : Form.inChart (a • A) p = a • Form.inChart A p := by
    ext y v
    rfl
  constructor
  · intro p
    rw [heq]
    exact (hA p).const_smul a
  · intro p y hy
    rw [heq,extDerivWithin_smul a _ ((chartAt E p).open_target.uniqueDiffOn y hy),hc p y hy]
    simp

#print axioms exteriorDerivative_model
#print axioms exteriorDerivative_inChart
#print axioms exteriorDerivative_isSmooth
#print axioms exteriorDerivative_isClosed
#print axioms smul_smooth_closed
end CannasHarness.Smooth.Ch16LocalExteriorCalculus
