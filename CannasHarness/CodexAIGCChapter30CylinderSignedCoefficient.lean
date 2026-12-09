import CannasHarness.CodexAIGCChapter30LocalDHDensity
import CannasHarness.CodexAIGCUnnumbered02CotangentNaturality
import CannasHarness.CodexAIGCUnnumbered24SignedProduct
import CannasHarness.CodexAIGCUnnumbered17FixedCovectorLeibniz

/-! Cannas da Silva §30.3, author PDF physical 203 / printed 195 b015–017.
The signed cylinder coefficient in native tangent coordinates. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Module ContinuousAlternatingMap
open scoped Manifold ContDiff Topology Matrix
namespace CannasHarness.Smooth.Ch30LocalDHDensity

section Leibniz
variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M]
local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The real scalar product rule, evaluated on ordered native tangent inputs. -/
private theorem dscale_eval (f : M → ℝ) (hf : ContMDiff IH IR ∞ f) (α : Form H M 1)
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

omit [FiniteDimensional ℝ E] in
private theorem cylFst_pullback_chart (α : Form E Z 1) (p : Z × ℝ) (q : E × ℝ)
    (hq : q ∈ (chartAt (E × ℝ) p).target) :
    Form.inChart (Form.pullback (E := E × ℝ) (@Prod.fst Z ℝ) α) p q =
      (Form.inChart α p.1 q.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℝ) := by
  let a := (chartAt E p.1).symm
  let b := (chartAt ℝ p.2).symm
  change q.1 ∈ (chartAt E p.1).target ∧ q.2 ∈ (chartAt ℝ p.2).target at hq
  have ha : MDifferentiableAt IZ IZ a q.1 :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := IZ) (n := ∞) p.1) hq.1).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt IR IR b q.2 :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := IR) (n := ∞) p.2) hq.2).mdifferentiableAt (by simp)
  have hD : (mfderiv IC IC ((chartAt (E × ℝ) p).symm) q :
      E × ℝ →L[ℝ] E × ℝ) =
      (mfderiv IZ IZ a q.1).prodMap (mfderiv IR IR b q.2) := by
    rw [modelWithCornersSelf_prod]
    rw [← chartedSpaceSelf_prod (H := E) (H' := ℝ)]
    exact mfderiv_prodMap ha hb
  unfold Form.inChart Form.pullback
  rw [cylFst_deriv]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change α (a q.1) ((ContinuousLinearMap.fst ℝ E ℝ) ∘
    ((mfderiv IC IC ((chartAt (E × ℝ) p).symm) q : E × ℝ →L[ℝ] E × ℝ) ∘ v)) =
    α (a q.1) ((mfderiv IZ IZ a q.1) ∘ ((ContinuousLinearMap.fst ℝ E ℝ) ∘ v))
  rw [hD]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem cylFst_pullback_smooth (α : Form E Z 1) (hα : α.IsSmooth) :
    (Form.pullback (E := E × ℝ) (@Prod.fst Z ℝ) α).IsSmooth := by
  intro p
  let L := ContinuousLinearMap.fst ℝ E ℝ
  let C : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ((E × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :=
    compContinuousLinearMapCLM L
  have hm : MapsTo L (chartAt (E × ℝ) p).target (chartAt E p.1).target := fun _ hq => hq.1
  have h := (C.contDiff.comp_contDiffOn (hα p.1)).comp L.contDiff.contDiffOn hm
  apply h.congr
  exact fun q hq => cylFst_pullback_chart α p q hq

omit [FiniteDimensional ℝ E] in
/-- Actual signed cylinder coupling form on arbitrary ordered tangent pairs.
The mixed term is α ∧ dx, not dx ∧ α. -/
theorem couplingForm_eval_split (π : Z → B) (hπ : ContMDiff IZ IB ∞ π)
    (w : SymplecticForm F B) (α : Form E Z 1) (hα : α.IsSmooth)
    (β : Form F B 2) (hβ : Form.pullback π β = Form.exteriorDerivative α)
    (p : Z × ℝ) (u v : E × ℝ) :
    Form.eval₂ (couplingForm π w α) p u v =
      Form.eval₂ (w.form - p.2 • β) (π p.1)
        (mfderiv IZ IB π p.1 u.1) (mfderiv IZ IB π p.1 v.1) +
      Form.eval₁ α p.1 u.1 * v.2 - Form.eval₁ α p.1 v.1 * u.2 := by
  let a := Form.pullback (E := E × ℝ) (@Prod.fst Z ℝ) α
  have hda := Ch02Cotangent.exteriorDerivative_pullback_real _ cylFst_smooth α hα p
  have h := dscale_eval (@Prod.snd Z ℝ) cylSnd_smooth a (cylFst_pullback_smooth α hα) p u v
  rw [cylSnd_deriv] at h
  have hA (t : E × ℝ) : Form.eval₁ a p t = Form.eval₁ α p.1 t.1 := by
    unfold a Form.eval₁ Form.pullback
    rw [cylFst_deriv]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  have hdA : Form.eval₂ (Form.exteriorDerivative a) p u v =
      Form.eval₂ β (π p.1) (mfderiv IZ IB π p.1 u.1) (mfderiv IZ IB π p.1 v.1) := by
    change Form.exteriorDerivative (Form.pullback (E := E × ℝ) (@Prod.fst Z ℝ) α) p ![u,v] = _
    rw [hda,cylFst_deriv,← hβ]
    unfold Form.pullback Form.eval₂
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hπF := mfderiv_comp p (hπ.mdifferentiableAt (by simp) (x := p.1))
    ((cylFst_smooth (E := E) (Z := Z)).mdifferentiableAt (by simp) (x := p))
  rw [cylFst_deriv] at hπF
  have hw : Form.eval₂ (Form.pullback (E := E × ℝ) (fun q : Z × ℝ => π q.1) w.form) p u v =
      Form.eval₂ w.form (π p.1) (mfderiv IZ IB π p.1 u.1) (mfderiv IZ IB π p.1 v.1) := by
    change (w.form (π p.1)) ((mfderiv IC IB (π ∘ Prod.fst) p) ∘ ![u,v]) = _
    rw [hπF]
    unfold Form.eval₂
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold couplingForm
  change Form.eval₂ (Form.pullback (E := E × ℝ) (fun q : Z × ℝ => π q.1) w.form) p u v -
    Form.eval₂ (Form.exteriorDerivative (fun q : Z × ℝ => q.2 • a q)) p u v = _
  rw [hw,h,hA,hA,hdA]
  change _ = Form.eval₂ w.form (π p.1) _ _ - p.2 * Form.eval₂ β (π p.1) _ _ + _ - _
  change _ - (p.2 * _ + u.2 * _ - v.2 * _) = _
  ring

omit [FiniteDimensional ℝ E] in
/-- The exact positive mixed coefficient on the lifted circle generator and
the increasing moment parameter. -/
theorem couplingForm_eval_orbit_time (π : Z → B) (hπ : ContMDiff IZ IB ∞ π)
    (w : SymplecticForm F B) (α : Form E Z 1) (hα : α.IsSmooth)
    (β : Form F B 2) (hβ : Form.pullback π β = Form.exteriorDerivative α)
    (p : Z × ℝ) (orbit : E) (hn : Form.eval₁ α p.1 orbit = 1) :
    Form.eval₂ (couplingForm π w α) p (orbit,0) ((0:E),1) = 1 := by
  rw [couplingForm_eval_split π hπ w α hα β hβ]
  have hz (A : Form F B 2) (q : B) (a : F) : Form.eval₂ A q a 0 = 0 :=
    (A q).map_coord_zero 1 rfl
  let D : E →L[ℝ] F := mfderiv IZ IB π p.1
  change Form.eval₂ (w.form - p.2 • β) (π p.1) (D orbit) (D 0) +
    Form.eval₁ α p.1 orbit * 1 - Form.eval₁ α p.1 0 * 0 = 1
  rw [D.map_zero, hz, hn]
  ring

omit [FiniteDimensional ℝ E] in
/-- Actual cylinder determinant on an ordered horizontal/orbit/time frame.
The unit mixed block is exposed with its source sign. This pointwise statement
does not yet identify a global chart measure or assert the factorial wedge formula. -/
theorem couplingForm_split_frame_det {n : ℕ} (π : Z → B) (hπ : ContMDiff IZ IB ∞ π)
    (w : SymplecticForm F B) (α : Form E Z 1) (hα : α.IsSmooth)
    (β : Form F B 2) (hβ : Form.pullback π β = Form.exteriorDerivative α)
    (p : Z × ℝ) (horiz : Fin n → E) (orbit : E)
    (hh : ∀ i, Form.eval₁ α p.1 (horiz i) = 0)
    (hn : Form.eval₁ α p.1 orbit = 1)
    (ho : (mfderiv IZ IB π p.1 : E →L[ℝ] F) orbit = 0) :
    let e : Fin n ⊕ Fin 2 → E × ℝ := Sum.elim (fun i => (horiz i,0)) ![(orbit,0),(0,1)]
    let D : E →L[ℝ] F := mfderiv IZ IB π p.1
    let A : Matrix (Fin n) (Fin n) ℝ :=
      fun i j => Form.eval₂ (w.form - p.2 • β) (π p.1) (D (horiz i)) (D (horiz j))
    let K : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℝ :=
      fun i j => Form.eval₂ (couplingForm π w α) p (e i) (e j)
    K = Matrix.fromBlocks A 0 0 !![0,1;-1,0] ∧ K.det = A.det := by
  dsimp only
  let D : E →L[ℝ] F := mfderiv IZ IB π p.1
  let t : Fin n ⊕ Fin 2 → E × ℝ := Sum.elim (fun i => (horiz i,0)) ![(orbit,0),(0,1)]
  let A : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => Form.eval₂ (w.form - p.2 • β) (π p.1) (D (horiz i)) (D (horiz j))
  let K : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℝ :=
    fun i j => Form.eval₂ (couplingForm π w α) p (t i) (t j)
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;-1,0]
  have H (u v : E × ℝ) :
      Form.eval₂ (couplingForm π w α) p u v =
        Form.eval₂ (w.form - p.2 • β) (π p.1) (D u.1) (D v.1) +
        Form.eval₁ α p.1 u.1 * v.2 - Form.eval₁ α p.1 v.1 * u.2 :=
    couplingForm_eval_split π hπ w α hα β hβ p u v
  have hz₀ (a : F) : Form.eval₂ (w.form - p.2 • β) (π p.1) 0 a = 0 :=
    ((w.form - p.2 • β) (π p.1)).map_coord_zero 0 rfl
  have hz₁ (a : F) : Form.eval₂ (w.form - p.2 • β) (π p.1) a 0 = 0 :=
    ((w.form - p.2 • β) (π p.1)).map_coord_zero 1 rfl
  have ha₀ : Form.eval₁ α p.1 0 = 0 := (α p.1).map_coord_zero 0 rfl
  have hoD : D orbit = 0 := ho
  have heq : K = Matrix.fromBlocks A 0 0 J := by
    ext i j
    change Form.eval₂ (couplingForm π w α) p (t i) (t j) = _
    rw [H]
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [t,A]
      | inr j => fin_cases j <;> simp [t,hoD,hh,hz₁]
    | inr i =>
      cases j with
      | inl j => fin_cases i <;> simp [t,hoD,hh,hz₀]
      | inr j => fin_cases i <;> fin_cases j <;> simp [t,hoD,hn,J,hz₀,ha₀]
  change K = Matrix.fromBlocks A 0 0 J ∧ K.det = A.det
  refine ⟨heq,?_⟩
  rw [heq,Matrix.det_fromBlocks_zero₂₁]
  have hJ : J.det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [J]
  rw [hJ,mul_one]


omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ Z]
  [IsManifold 𝓘(ℝ,F) ∞ B] in
/-- The actual quotient kills the normalized orbit tangent differentially;
not a freestanding verticality assumption. -/
theorem principalProjection_fundamental_zero
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
    (ψ : SmoothAction ℝ G E Z) (π : Z → B) (hπ : IsPrincipalBundle (F := F) ψ π) (z : Z) :
    (mfderiv IZ IB π z : E →L[ℝ] F) (ψ.fundamental (1:ℝ) z) = 0 := by
  let a : G → Z := fun g => ψ.action g z
  have ha : ContMDiff IR IZ ∞ a := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have ha₁ : a 1 = z := ψ.one z
  have he : π ∘ a = fun _ => π z := by
    funext g
    have h : a g ∈ ψ.orbit z := ⟨g,rfl⟩
    rw [← hπ.fibers z] at h
    exact h
  have HC := mfderiv_comp (1 : G)
    (hπ.projection_smooth.mdifferentiableAt (by simp) (x := a 1))
    (ha.mdifferentiableAt (by simp) (x := (1:G)))
  rw [he,mfderiv_const,ha₁] at HC
  exact (DFunLike.congr_fun HC (1:ℝ)).symm

end Cylinder

section AlternatingRank
open Ch17HodgeCovector Ch17IntegratedAdjoint Ch17CoordinateWedge

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {nP nQ k l : ℕ}

/-- Functoriality of the repository's genuine signed shuffle across
different dimensions, as needed for the projection and two-variable factor. -/
theorem cylinder_wedge_pullback (b : Basis (Fin nP) ℝ P) (c : Basis (Fin nQ) ℝ Q)
    (L : P →L[ℝ] Q) (A : AlternatingFiber Q k) (B : AlternatingFiber Q l) :
    (wedgeCAM c A B).compContinuousLinearMap L =
      wedgeCAM b (A.compContinuousLinearMap L) (B.compContinuousLinearMap L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeCAM_apply,
    AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  induction σ using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
    rfl

omit [FiniteDimensional ℝ P] in
theorem cylinder_highDegree_pullback_zero (L : P →L[ℝ] Q)
    (A : AlternatingFiber Q k) (h : Module.finrank ℝ Q < k) :
    A.compContinuousLinearMap L = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change A.toAlternatingMap (L ∘ v) = 0
  apply AlternatingMap.map_linearDependent
  intro hi
  have H := hi.fintype_card_le_finrank (R := ℝ)
  simp only [Fintype.card_fin] at H
  omega

def fiberWedgePower (b : Basis (Fin nP) ℝ P) (A : AlternatingFiber P 2) :
    (m : ℕ) → AlternatingFiber P (2*m)
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ P (Fin 0) 1
  | m + 1 => wedgeCAM b (fiberWedgePower b A m) A

theorem cylinder_fiberWedgePower_pullback (b : Basis (Fin nP) ℝ P) (c : Basis (Fin nQ) ℝ Q)
    (L : P →L[ℝ] Q) (A : AlternatingFiber Q 2) (m : ℕ) :
    fiberWedgePower b (A.compContinuousLinearMap L) m =
      (fiberWedgePower c A m).compContinuousLinearMap L := by
  induction m with
  | zero => ext v; rfl
  | succ m hm =>
    rw [fiberWedgePower,fiberWedgePower,hm,cylinder_wedge_pullback b c]

/-- The pure base contribution of a cylinder over dimension 2m vanishes
in power m+1, since it factors through the actual quotient derivative. -/
theorem cylinder_basePower_succ_zero (b : Basis (Fin nP) ℝ P) (c : Basis (Fin nQ) ℝ Q)
    (L : P →L[ℝ] Q) (A : AlternatingFiber Q 2) (m : ℕ) (hm : Module.finrank ℝ Q = 2*m) :
    fiberWedgePower b (A.compContinuousLinearMap L) (m+1) = 0 := by
  rw [cylinder_fiberWedgePower_pullback b c L A]
  exact cylinder_highDegree_pullback_zero _ _ (by omega)

/-- The square of the mixed factor vanishes: it is pulled back from two
real coordinates (connection evaluation, moment-coordinate differential). -/
theorem cylinder_twoRealFactor_sq_zero (b : Basis (Fin nP) ℝ P)
    (L : P →L[ℝ] (ℝ × ℝ)) (M : AlternatingFiber (ℝ × ℝ) 2) :
    wedgeCAM b (M.compContinuousLinearMap L) (M.compContinuousLinearMap L) = 0 := by
  rw [← cylinder_wedge_pullback b (Module.Basis.finTwoProd ℝ) L M M]
  apply cylinder_highDegree_pullback_zero
  rw [Module.finrank_prod]
  simp

end AlternatingRank


section ActualVanishing
open Ch17HodgeCovector Ch17IntegratedAdjoint Ch17CoordinateWedge

private def coordinateArea : AlternatingFiber (ℝ × ℝ) 2 :=
  wedgeCAM (Module.Basis.finTwoProd ℝ)
    (degreeOne (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (degreeOne (ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem coordinateArea_eval (u v : ℝ × ℝ) :
    coordinateArea ![u,v] = u.1 * v.2 - v.1 * u.2 := by
  have h := wedgeCAM_one_apply (Module.Basis.finTwoProd ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (degreeOne (ContinuousLinearMap.snd ℝ ℝ ℝ)) (![u,v] : Fin 2 → ℝ × ℝ)
  have hh : (![u,v] : Fin 2 → ℝ × ℝ) ∘ finCongr (Nat.add_comm 1 1) = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have h0 : (0 : Fin 2).removeNth (![u,v] : Fin 2 → ℝ × ℝ) = ![v] := by
    funext j
    fin_cases j
    rfl
  have h1 : (1 : Fin 2).removeNth (![u,v] : Fin 2 → ℝ × ℝ) = ![u] := by
    funext j
    fin_cases j
    rfl
  rw [hh, Fin.sum_univ_two,h0,h1] at h
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_zsmul,neg_zsmul] at h
  have hfst₀ : ContinuousLinearMap.fst ℝ ℝ ℝ ((![u,v] : Fin 2 → ℝ × ℝ) 0) = u.1 := rfl
  have hfst₁ : ContinuousLinearMap.fst ℝ ℝ ℝ ((![u,v] : Fin 2 → ℝ × ℝ) 1) = v.1 := rfl
  have hsnd (x : ℝ × ℝ) : (degreeOne (ContinuousLinearMap.snd ℝ ℝ ℝ)) ![x] = x.2 := rfl
  rw [hfst₀,hfst₁,hsnd,hsnd] at h
  exact h.trans (sub_eq_add_neg _ _).symm

variable {E F Z B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

local instance (priority := 10) cylVanishingCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  prodChartedSpace E Z ℝ ℝ

private def connectionCLM (α : Form E Z 1) (z : Z) : E →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm (α z)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem connectionCLM_eval (α : Form E Z 1) (z : Z) (u : E) :
    connectionCLM α z u = Form.eval₁ α z u := by
  let A := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun a : AlternatingFiber E 1 => a ![u]) (A.apply_symm_apply (α z))

def cylinderReducedFactor (π : Z → B) (w : SymplecticForm F B)
    (β : Form F B 2) (p : Z × ℝ) : AlternatingFiber (E × ℝ) 2 :=
  ((w.form - p.2 • β) (π p.1)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p.1 : E →L[ℝ] F).comp (ContinuousLinearMap.fst ℝ E ℝ))

def cylinderMixedFactor (α : Form E Z 1) (p : Z × ℝ) : AlternatingFiber (E × ℝ) 2 :=
  coordinateArea.compContinuousLinearMap
    (((connectionCLM α p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
      (ContinuousLinearMap.snd ℝ E ℝ))

/-- Actual cylinder form equals the factored pullbacks; the
top pure reduced term and the square of the mixed term really vanish. -/
theorem couplingForm_factors_vanish {n s : ℕ} (b : Basis (Fin n) ℝ (E × ℝ))
    (c : Basis (Fin s) ℝ F) (π : Z → B)
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ π)
    (w : SymplecticForm F B) (α : Form E Z 1) (hα : α.IsSmooth)
    (β : Form F B 2) (hβ : Form.pullback π β = Form.exteriorDerivative α)
    (p : Z × ℝ) (m : ℕ) (hm : Module.finrank ℝ F = 2*m) :
    let A := cylinderReducedFactor π w β p
    let B := cylinderMixedFactor α p
    couplingForm π w α p = A+B ∧
      fiberWedgePower b A (m+1) = 0 ∧ wedgeCAM b B B = 0 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · ext v
    have hv : v = ![v 0,v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    let u : E × ℝ := v 0
    let t : E × ℝ := v 1
    change Form.eval₂ (couplingForm π w α) p u t =
      (show AlternatingFiber (E × ℝ) 2 from cylinderReducedFactor π w β p + cylinderMixedFactor α p) ![u,t]
    rw [couplingForm_eval_split π hπ w α hα β hβ]
    simp only [ContinuousAlternatingMap.add_apply, cylinderReducedFactor, cylinderMixedFactor,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    let L := ((connectionCLM α p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
      (ContinuousLinearMap.snd ℝ E ℝ)
    have hL : (L : E × ℝ → ℝ × ℝ) ∘ ![u,t] = ![L u,L t] := by
      funext i
      fin_cases i <;> rfl
    change _ = _ + coordinateArea ((L : E × ℝ → ℝ × ℝ) ∘ ![u,t])
    rw [hL,coordinateArea_eval]
    let D := (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p.1 : E →L[ℝ] F)
    have hD : (D.comp (ContinuousLinearMap.fst ℝ E ℝ) : E × ℝ → F) ∘ ![u,t] =
        ![D u.1,D t.1] := by
      funext i
      fin_cases i <;> rfl
    rw [hD]
    change _ = Form.eval₂ (w.form - p.2 • β) (π p.1) (D u.1) (D t.1) +
      (connectionCLM α p.1 u.1 * t.2 - connectionCLM α p.1 t.1 * u.2)
    rw [connectionCLM_eval,connectionCLM_eval]
    ring
  · exact cylinder_basePower_succ_zero b c _ _ m hm
  · exact cylinder_twoRealFactor_sq_zero b _ _

end ActualVanishing

#print axioms couplingForm_eval_split
#print axioms couplingForm_eval_orbit_time
#print axioms couplingForm_split_frame_det
#print axioms principalProjection_fundamental_zero
#print axioms cylinder_wedge_pullback
#print axioms cylinder_basePower_succ_zero
#print axioms cylinder_twoRealFactor_sq_zero
#print axioms couplingForm_factors_vanish
end CannasHarness.Smooth.Ch30LocalDHDensity
