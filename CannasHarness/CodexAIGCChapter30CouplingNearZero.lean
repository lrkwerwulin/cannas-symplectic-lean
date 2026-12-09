import CannasHarness.CodexAIGCChapter30PrincipalCoordinateVolume
import CannasHarness.CodexAIGCChapter23NativeReducedSmooth
import CannasHarness.CodexAIGCChapter25CircleTangentEquivalence
import CannasHarness.CodexAIGCChapter30CircleLocalDeRhamDifferential
import CannasHarness.CodexAIGCChapter30CircleFixedCoverTotalH2

/-! Cannas da Silva §30.2 Lemma 30.5, physical201 / printed193, b002: native moment cylinder,
smoothness, closedness and nondegeneracy at the zero level. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Module ContinuousAlternatingMap
open scoped Manifold ContDiff Topology Matrix
namespace CannasHarness.Smooth.Ch30CouplingNearZero
open Ch30LocalDHDensity Ch30Chern Ch17HodgeOverlap
section Leibniz
variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M]
local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The real scalar product rule, evaluated on ordered native tangent inputs. -/
private theorem zeroCylinder_dscale_eval (f : M → ℝ) (hf : ContMDiff IH IR ∞ f) (α : Form H M 1)
    (hα : α.IsSmooth) (p : M) (u v : H) :
    Form.eval₂ (Form.exteriorDerivative (fun p => f p • α p)) p u v =
      f p * Form.eval₂ (Form.exteriorDerivative α) p u v +
      (show ℝ from mfderiv IH IR f p u) * Form.eval₁ α p v -
      (show ℝ from mfderiv IH IR f p v) * Form.eval₁ α p u := by
  let c := chartAt H p
  let y := c p
  let D : H →L[ℝ] H := mfderiv IH IH c p
  let A := Form.inChart α p
  let g := f ∘ c.symm
  have hp : p ∈ c.source := mem_chart_source H p
  have hy : y ∈ c.target := c.map_source hp
  have ht := (c.open_target.uniqueDiffOn (𝕜 := ℝ)) y hy
  have hcm : ContMDiffOn IH IH ∞ c.symm c.target := contMDiffOn_chart_symm
  have hgm : ContMDiffAt IH IR ∞ g y :=
    hf.contMDiffAt.comp y (hcm.contMDiffAt (c.open_target.mem_nhds hy))
  have hgd := (hgm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hAm := (hα p y hy).differentiableWithinAt (by simp)
  have hF : fderivWithin ℝ (fun q => g q • A q) c.target y =
      g y • fderivWithin ℝ A c.target y + (fderiv ℝ g y).smulRight (A y) :=
    (hgd.hasFDerivWithinAt.smul hAm.hasFDerivWithinAt).fderivWithin ht
  have hchart : Form.inChart (fun p => f p • α p) p = (fun q => g q • A q) := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro t
    rfl
  have hD : mfderiv IH IR f p = (fderiv ℝ g y).comp D := by
    have hc : ContMDiffOn IH IH ∞ c c.source := contMDiffOn_chart
    have he : g ∘ c =ᶠ[𝓝 p] f := by
      filter_upwards [c.open_source.mem_nhds hp] with x hx
      exact congrArg f (c.left_inv hx)
    have HC := mfderiv_comp p (hgm.mdifferentiableAt (by simp))
      ((hc.contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp))
    change mfderiv IH IR (g ∘ (c : M → H)) p = _ at HC
    rw [he.mfderiv_eq,mfderiv_eq_fderiv] at HC
    exact HC
  have ha (t : H) : A y ![D t] = Form.eval₁ α p t := by
    have hm := (hcm.contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have hc : ContMDiffOn IH IH ∞ c c.source := contMDiffOn_chart
    have he : c.symm ∘ c =ᶠ[𝓝 p] id := by
      filter_upwards [c.open_source.mem_nhds hp] with x hx
      exact c.left_inv hx
    have HC := mfderiv_comp p hm
      ((hc.contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp))
    change mfderiv IH IH ((c.symm : H → M) ∘ (c : M → H)) p = _ at HC
    rw [he.mfderiv_eq,mfderiv_id] at HC
    have hh : mfderiv IH IH c.symm y (D t) = t := (DFunLike.congr_fun HC t).symm
    unfold A Form.inChart Form.pullback Form.eval₁
    rw [show c.symm y = p from c.left_inv hp]
    change α p ((mfderiv IH IH c.symm y) ∘ ![D t]) = α p ![t]
    congr 1
    funext i
    fin_cases i
    exact hh
  have hg : g y = f p := congrArg f (c.left_inv hp)
  change extDerivWithin (Form.inChart (fun p => f p • α p) p) c.target y
    ((D : H → H) ∘ ![u,v]) = _
  rw [hchart]
  have hv : (D : H → H) ∘ ![u,v] = ![D u,D v] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  change extDerivWithin (fun q => g q • A q) c.target y ![D u,D v] =
    f p * extDerivWithin A c.target y ((D : H → H) ∘ ![u,v]) + _ - _
  rw [hv,hD]
  simp only [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [hF]
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,
    Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_zsmul, neg_zsmul]
  have hrem₀ : (0 : Fin 2).removeNth (![D u,D v] : Fin 2 → H) = ![D v] := by
    funext i
    fin_cases i
    rfl
  have hrem₁ : (1 : Fin 2).removeNth (![D u,D v] : Fin 2 → H) = ![D u] := by
    funext i
    fin_cases i
    rfl
  rw [hrem₀,hrem₁]
  change (g y * fderivWithin ℝ A c.target y (D u) ![D v] +
    fderiv ℝ g y (D u) * A y ![D v]) +
    -(g y * fderivWithin ℝ A c.target y (D v) ![D u] +
      fderiv ℝ g y (D v) * A y ![D u]) =
    f p * (fderivWithin ℝ A c.target y (D u) ![D v] +
      -(fderivWithin ℝ A c.target y (D v) ![D u])) +
    fderiv ℝ g y (D u) * Form.eval₁ α p v -
    fderiv ℝ g y (D v) * Form.eval₁ α p u
  rw [hg,ha u,ha v]
  ring

end Leibniz

section Cylinder

variable {E F Z B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

local instance (priority := 10) cylCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  prodChartedSpace E Z ℝ ℝ

local instance cylManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  have h : IsManifold (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

local notation "IZ" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,E × ℝ)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylFst_smooth : ContMDiff IC IZ ∞ (@Prod.fst Z ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylSnd_smooth : ContMDiff IC IR ∞ (@Prod.snd Z ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylFst_deriv (p : Z × ℝ) :
    (mfderiv IC IZ Prod.fst p : (E × ℝ) →L[ℝ] E) = ContinuousLinearMap.fst ℝ E ℝ := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst (x := p)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylSnd_deriv (p : Z × ℝ) :
    (mfderiv IC IR Prod.snd p : (E × ℝ) →L[ℝ] ℝ) = ContinuousLinearMap.snd ℝ E ℝ := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_snd (x := p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem scalarTime_smooth (a : Form (E × ℝ) (Z × ℝ) 1) (ha : a.IsSmooth) :
    (Form.IsSmooth (fun p : Z × ℝ => p.2 • a p)) := by
  intro p
  let c := chartAt (E × ℝ) p
  let g : E × ℝ → ℝ := Prod.snd ∘ c.symm
  have hs : ContMDiffOn IC IR ∞ g c.target :=
    (cylSnd_smooth (E := E) (Z := Z)).comp_contMDiffOn
      (contMDiffOn_chart_symm (I := IC) (x := p))
  have hg : ContDiffOn ℝ ∞ g c.target := hs.contDiffOn
  have he : Form.inChart (fun q : Z × ℝ => q.2 • a q) p =
      fun y => g y • Form.inChart a p y := by
    funext y
    ext v
    rfl
  rw [he]
  exact hg.smul (ha p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem smoothOnUniv_of_smooth {k : ℕ}
    {ξf : Form (E × ℝ) (Z × ℝ) k} (hξf : ξf.IsSmooth) :
    ξf.IsSmoothOn univ := by
  intro p
  exact (hξf p).mono inter_subset_left

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem smooth_of_smoothOnUniv {k : ℕ}
    {ξf : Form (E × ℝ) (Z × ℝ) k} (hξf : ξf.IsSmoothOn univ) : ξf.IsSmooth := by
  intro p v hv
  exact (hξf p v ⟨hv,mem_univ _⟩).mono fun y hy => ⟨hy,mem_univ _⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem coordDifferentiable {k : ℕ}
    {ξf : Form (E × ℝ) (Z × ℝ) k} (hξf : ξf.IsSmooth) (p : Z × ℝ) :
    ChartDifferentiableAt ξf p := by
  let c := chartAt (E × ℝ) p
  have hi : c p ∈ c.target := c.map_source (mem_chart_source _ _)
  exact ((hξf p _ hi).contDiffAt (c.open_target.mem_nhds hi)).differentiableAt (by simp)

/-- The actual coupling form is globally smooth and closed on its native
product model. Nondegeneracy is handled separately. -/
theorem couplingForm_smooth_closed_native (π : Z → B) (hπ : ContMDiff IZ IB ∞ π)
    (w : SymplecticForm F B) (α : Form E Z 1) (hα : α.IsSmooth) :
    (couplingForm π w α).IsSmooth ∧ ∀ p : Z × ℝ,
      (couplingForm π w α).exteriorDerivative p = 0 := by
  let f : Z × ℝ → B := π ∘ Prod.fst
  let a := Form.pullback (E := E × ℝ) (@Prod.fst Z ℝ) α
  let s : Form (E × ℝ) (Z × ℝ) 1 := fun p => p.2 • a p
  let u := Form.pullback (E := E × ℝ) f w.form
  have hf : ContMDiff IC IB ∞ f := hπ.comp cylFst_smooth
  have ha : a.IsSmooth := Ch25Curvature.scalarOneForm_pullback_isSmooth _ cylFst_smooth α hα
  have hs : s.IsSmooth := scalarTime_smooth a ha
  have hd : s.exteriorDerivative.IsSmooth :=
    smooth_of_smoothOnUniv (exteriorDerivative_smoothOn s isOpen_univ (smoothOnUniv_of_smooth hs))
  have hu : u.IsSmooth := Ch23ProperSlice.form₂_pullback_smooth f hf w.form w.isSymplectic.1
  constructor
  · intro p
    change ContDiffOn ℝ ∞ (Form.inChart (u - s.exteriorDerivative) p) _
    have he : Form.inChart (u - s.exteriorDerivative) p =
        Form.inChart u p - Form.inChart s.exteriorDerivative p := by
      funext x
      ext v
      rfl
    rw [he]
    exact (hu p).sub (hd p)
  · intro p
    change (u - s.exteriorDerivative).exteriorDerivative p = 0
    rw [exteriorDerivative_sub_at _ _ _ (coordDifferentiable hu p) (coordDifferentiable hd p),
      exteriorDerivative_sq_onOpen s isOpen_univ (smoothOnUniv_of_smooth hs) p (mem_univ p),
      sub_zero]
    have hw0 : w.form.exteriorDerivative (f p) = 0 := by
      let c := chartAt F (f p)
      have hy : c (f p) ∈ c.target := c.map_source (mem_chart_source _ _)
      have h := w.isSymplectic.2.1 (f p) (c (f p)) hy
      change (extDerivWithin (Form.inChart w.form (f p)) c.target (c (f p))).compContinuousLinearMap _ = 0
      rw [h]
      ext v
      rfl
    rw [show u.exteriorDerivative p = _ from
      Ch02Cotangent.exteriorDerivative_pullback_real f hf w.form w.isSymplectic.1 p,hw0]
    ext v
    rfl

omit [FiniteDimensional ℝ E] in
/-- Exact native signed split at time zero. This does not assume descended
curvature: the curvature term vanishes literally because the time is zero. -/
theorem couplingForm_eval_at_zero (π : Z → B) (hπ : ContMDiff IZ IB ∞ π)
    (w : SymplecticForm F B) (α : Form E Z 1) (hα : α.IsSmooth)
    (z : Z) (u v : E × ℝ) :
    Form.eval₂ (couplingForm π w α) (z,0) u v =
      Form.eval₂ w.form (π z) (mfderiv IZ IB π z u.1) (mfderiv IZ IB π z v.1) +
      Form.eval₁ α z u.1 * v.2 - Form.eval₁ α z v.1 * u.2 := by
  let p : Z × ℝ := (z,0)
  let a := Form.pullback (E := E × ℝ) (@Prod.fst Z ℝ) α
  have ha : a.IsSmooth := Ch25Curvature.scalarOneForm_pullback_isSmooth _ cylFst_smooth α hα
  have h := zeroCylinder_dscale_eval (@Prod.snd Z ℝ) cylSnd_smooth a ha p u v
  rw [cylSnd_deriv] at h
  have hA (t : E × ℝ) : Form.eval₁ a p t = Form.eval₁ α z t.1 := by
    unfold a Form.eval₁ Form.pullback
    rw [cylFst_deriv]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  have hπF := mfderiv_comp p (hπ.mdifferentiableAt (by simp) (x := p.1))
    ((cylFst_smooth (E := E) (Z := Z)).mdifferentiableAt (by simp) (x := p))
  rw [cylFst_deriv] at hπF
  have hw : Form.eval₂ (Form.pullback (E := E × ℝ) (fun q : Z × ℝ => π q.1) w.form) p u v =
      Form.eval₂ w.form (π z) (mfderiv IZ IB π z u.1) (mfderiv IZ IB π z v.1) := by
    change (w.form (π z)) ((mfderiv IC IB (π ∘ Prod.fst) p) ∘ ![u,v]) = _
    rw [hπF]
    unfold Form.eval₂
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold couplingForm
  change Form.eval₂ (Form.pullback (E := E × ℝ) (fun q : Z × ℝ => π q.1) w.form) p u v -
    Form.eval₂ (Form.exteriorDerivative (fun q : Z × ℝ => q.2 • a q)) p u v = _
  rw [hw,h,hA,hA]
  change _ - (0 * _ + u.2 * _ - v.2 * _) = _
  ring

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ Z] [IsManifold 𝓘(ℝ,F) ∞ B] in
/-- Surjectivity of the actual native quotient derivative follows directly
from the smooth local principal trivialization at the point in question. -/
theorem principalProjection_derivative_surjective
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
    (ψ : SmoothAction ℝ G E Z) (π : Z → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (z : Z) : Function.Surjective (mfderiv IZ IB π z : E →L[ℝ] F) := by
  obtain ⟨U,hU,hy,e,hsrc,htgt,_,he,hproj,_⟩ := hπ.locally_trivial (π z)
  let g := (e z).2
  let t : B → B × G := fun y => (y,g)
  let s : B → Z := e.symm ∘ t
  have ht : ContMDiff IB (ModelWithCorners.prod IB IR) ∞ t :=
    contMDiff_id.prodMk contMDiff_const
  have hh : MapsTo t U e.target := by
    intro y hy'
    exact htgt ▸ ⟨hy',mem_univ _⟩
  have hs : ContMDiffAt IB IZ ∞ s (π z) :=
    (he.comp ht.contMDiffOn hh).contMDiffAt (hU.mem_nhds hy)
  have hzs : z ∈ e.source := hsrc ▸ hy
  have hsz : s (π z) = z := by
    change e.symm (π z,g) = z
    rw [← hproj z hzs]
    exact e.left_inv hzs
  have hcomp : π ∘ s =ᶠ[𝓝 (π z)] id := by
    filter_upwards [hU.mem_nhds hy] with y hy'
    exact (hproj _ (e.map_target (hh hy'))).symm.trans
      (congrArg Prod.fst (e.right_inv (hh hy')))
  have hD := mfderiv_comp (π z)
    (hπ.projection_smooth.mdifferentiableAt (by simp) (x := s (π z)))
    (hs.mdifferentiableAt (by simp))
  rw [hcomp.mfderiv_eq,mfderiv_id,hsz] at hD
  intro v
  exact ⟨(mfderiv IB IZ s (π z) : F →L[ℝ] E) v,
    (DFunLike.congr_fun hD v).symm⟩

/-- The native zero-level coupling form is nondegenerate for the original
principal circle model. No curvature descent or compactness is needed here. -/
theorem couplingForm_nondegenerate_at_zero
    {G : Type*} [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
    (ψ : SmoothAction ℝ G E Z) (π : Z → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (w : SymplecticForm F B) (α : Form E Z 1)
    (hα : IsNormalizedCircleConnection ψ α)
    (hDim : finrank ℝ E = finrank ℝ F + 1) (z : Z)
    (u : E × ℝ)
    (hu : ∀ v : E × ℝ, Form.eval₂ (couplingForm π w α) (z,0) u v = 0) :
    u = 0 := by
  let D : E →L[ℝ] F := mfderiv IZ IB π z
  let o : E := ψ.fundamental (1:ℝ) z
  have hDo : D o = 0 := principalProjection_fundamental_zero ψ π hπ z
  have hAo : Form.eval₁ α z o = 1 := hα.2.2 z
  have hsurj : Function.Surjective D := principalProjection_derivative_surjective ψ π hπ z
  have hzright (a : F) : Form.eval₂ w.form (π z) a 0 = 0 :=
    (w.form (π z)).map_coord_zero 1 rfl
  have H (v : E × ℝ) : Form.eval₂ w.form (π z) (D u.1) (D v.1) +
      Form.eval₁ α z u.1 * v.2 - Form.eval₁ α z v.1 * u.2 = 0 := by
    exact (couplingForm_eval_at_zero π hπ.projection_smooth w α hα.1 z u v).symm.trans (hu v)
  have ht : u.2 = 0 := by
    have h := H (o,0)
    change Form.eval₂ w.form (π z) (D u.1) (D o) +
      Form.eval₁ α z u.1 * 0 - Form.eval₁ α z o * u.2 = 0 at h
    rw [hDo,hzright,hAo,mul_zero,zero_add,one_mul,zero_sub,neg_eq_zero] at h
    exact h
  have hAl : Form.eval₁ α z u.1 = 0 := by
    have h := H (0,1)
    change Form.eval₂ w.form (π z) (D u.1) (D 0) +
      Form.eval₁ α z u.1 * 1 - Form.eval₁ α z 0 * u.2 = 0 at h
    rw [ht,mul_zero,sub_zero,D.map_zero,hzright,mul_one,zero_add] at h
    exact h
  have hDu : D u.1 = 0 := by
    apply w.isSymplectic.2.2 (π z)
    intro v
    obtain ⟨a,ha⟩ := hsurj v
    have h := H (a,0)
    change Form.eval₂ w.form (π z) (D u.1) (D a) +
      Form.eval₁ α z u.1 * 0 - Form.eval₁ α z a * u.2 = 0 at h
    simpa only [ha,ht,mul_zero,add_zero,sub_zero] using h
  have ho : o ≠ 0 := by
    intro ho
    have hz : Form.eval₁ α z 0 = 0 := (α z).map_coord_zero 0 rfl
    rw [ho,hz] at hAo
    exact zero_ne_one hAo
  have hle : ℝ ∙ o ≤ LinearMap.ker D.toLinearMap :=
    Submodule.span_le.mpr (by
      intro a ha
      have h := Set.mem_singleton_iff.mp ha
      subst a
      exact hDo)
  have hd := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,hDim] at hd
  have hker : ℝ ∙ o = LinearMap.ker D.toLinearMap :=
    Submodule.eq_of_le_of_finrank_le hle (by
      rw [finrank_span_singleton ho]
      omega)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (show u.1 ∈ ℝ ∙ o by rw [hker]; exact hDu)
  have hz : Form.eval₁ α z (c • o) = c * Form.eval₁ α z o := by
    change α z (![c • o] : Fin 1 → E) = c * α z ![o]
    have he : (![c • o] : Fin 1 → E) = Function.update ![o] 0 (c • o) := by
      funext i
      fin_cases i
      simp
    rw [he,ContinuousAlternatingMap.map_update_smul]
    have he' : Function.update (![o] : Fin 1 → E) 0 o = ![o] := by
      funext i
      fin_cases i
      simp
    rw [he']
    rfl
  have hc0 : c = 0 := by simpa [hc,hAl,hAo] using hz.symm
  have hleft : u.1 = 0 := by rw [← hc,hc0,zero_smul]
  exact Prod.ext hleft ht

end Cylinder
#print axioms couplingForm_smooth_closed_native
#print axioms couplingForm_eval_at_zero
#print axioms principalProjection_derivative_surjective
#print axioms couplingForm_nondegenerate_at_zero
end CannasHarness.Smooth.Ch30CouplingNearZero
