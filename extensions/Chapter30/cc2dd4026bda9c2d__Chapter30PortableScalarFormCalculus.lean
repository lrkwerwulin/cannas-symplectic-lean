import CannasHarness.Chapter27NativeSmoothClosedPullback

/-! Narrow portable adaptation of the original private ordered
Leibniz computation (archived Chapter30CylinderSignedCoefficient
source SHA 0564107fd70b54468f8281914541f3027065081d0ec6d214774dabdd87edfe5d).
We import only the genuine native calculus, not the old density
or large principal-form graph. This is reused calculus, not a new
numbered book result. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Module ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M]
local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The real scalar product rule, evaluated on ordered native tangent inputs. -/
theorem actual_native_scalar_one_form_exterior_eval (f : M → ℝ) (hf : ContMDiff IH IR ∞ f) (α : Form H M 1)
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


/-- The actual weighted form is smooth in every chart. -/
theorem actual_native_scalar_form_smooth {k : ℕ} (f : M → ℝ) (hf : ContMDiff IH IR ∞ f)
    (A : Form H M k) (hA : A.IsSmooth) : Form.IsSmooth ((fun p : M => f p • A p) : Form H M k) := by
  intro p
  let c := chartAt H p
  have hC : ContMDiffOn IH IH ∞ c.symm c.target := contMDiffOn_chart_symm
  have hs : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target := (hf.comp_contMDiffOn hC).contDiffOn
  exact (hs.smul (hA p)).congr (fun _ _ => by ext vs; rfl)

omit [IsManifold 𝓘(ℝ,H) ∞ M] in
/-- Subtraction of native smooth closed forms, directly checked in
the actual chartwise definition. -/
theorem actual_native_form_sub_smooth_closed {k : ℕ} (A B : Form H M k)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hcA : A.IsClosed) (hcB : B.IsClosed) :
    (A-B).IsSmooth ∧ (A-B).IsClosed := by
  have he (p : M) : Form.inChart (A-B) p=Form.inChart A p-Form.inChart B p := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  constructor
  · intro p
    rw [he]
    exact (hA p).sub (hB p)
  · intro p y hy
    rw [he,sub_eq_add_neg]
    have hneg : -Form.inChart B p=(-1:ℝ) • Form.inChart B p :=
      (neg_one_smul ℝ (Form.inChart B p)).symm
    rw [hneg]
    have ht := (chartAt H p).open_target.uniqueDiffOn (𝕜:=ℝ) y hy
    have hAd := (hA p y hy).differentiableWithinAt (by simp)
    have hBd : DifferentiableWithinAt ℝ ((-1:ℝ) • Form.inChart B p) (chartAt H p).target y :=
      ((hB p).const_smul (-1:ℝ) y hy).differentiableWithinAt (by simp)
    rw [extDerivWithin_add ht hAd hBd,extDerivWithin_smul _ _ ht,hcA p y hy,hcB p y hy]
    simp

#print axioms actual_native_scalar_one_form_exterior_eval
#print axioms actual_native_scalar_form_smooth
#print axioms actual_native_form_sub_smooth_closed
end CannasHarness.Smooth.Ch30ActualCircleCoupling
