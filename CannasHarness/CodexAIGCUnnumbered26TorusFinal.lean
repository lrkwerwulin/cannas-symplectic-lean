import CannasHarness.CodexAIGCUnnumbered26TorusArea
import CannasHarness.CodexAIGCUnnumbered26TorusSmooth
import CannasHarness.CodexAIGCUnnumbered24ResidualForm

/-! §26.4, physical p.175 b012: actual symplectic but non-Hamiltonian
first circle rotation on the two-torus. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch26TorusTranslation

local instance torusFinalCharts : ChartedSpace TorusModel Torus :=
  prodChartedSpace CircleModel Circle CircleModel Circle

local instance torusFinalManifold : IsManifold 𝓘(ℝ,TorusModel) ∞ Torus := by
  rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)]
  exact IsManifold.prod Circle Circle

/-- The actual angle area is a bundled symplectic form. -/
def torusAngularSymplecticForm : SymplecticForm TorusModel Torus :=
  ⟨angleArea, angleArea_smooth, angleArea_closed, angleArea_nondegenerate⟩

private theorem pullback_wedgeOne (f : Torus → Torus) (a b : Form TorusModel Torus 1) :
    Form.pullback (E := TorusModel) f (ch25WedgeOne a b) =
      ch25WedgeOne (Form.pullback (E := TorusModel) f a)
        (Form.pullback (E := TorusModel) f b) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  let d : TorusModel →L[ℝ] TorusModel := mfderiv 𝓘(ℝ,TorusModel) 𝓘(ℝ,TorusModel) f p
  have hdv : (fun i : Fin 2 => d (![v 0,v 1] i)) = ![d (v 0),d (v 1)] := by
    funext i
    fin_cases i <;> rfl
  change ch25WedgeOne a b (f p) (fun i => d (![v 0,v 1] i)) = _
  rw [hdv]
  change Form.eval₂ (ch25WedgeOne a b) (f p) (d (v 0)) (d (v 1)) =
    Form.eval₂ (ch25WedgeOne (Form.pullback (E := TorusModel) f a)
      (Form.pullback (E := TorusModel) f b)) p (v 0) (v 1)
  rw [ch25WedgeOne_eval, ch25WedgeOne_eval]
  have hd1 (x : TorusModel) : (fun i : Fin 1 => d (![x] i)) = ![d x] := by
    funext i
    fin_cases i
    rfl
  let a' : TorusModel [⋀^Fin 1]→L[ℝ] ℝ := a (f p)
  let b' : TorusModel [⋀^Fin 1]→L[ℝ] ℝ := b (f p)
  change a' ![d (v 0)] * b' ![d (v 1)] - a' ![d (v 1)] * b' ![d (v 0)] =
    a' (fun i => d (![v 0] i)) * b' (fun i => d (![v 1] i)) -
      a' (fun i => d (![v 1] i)) * b' (fun i => d (![v 0] i))
  erw [hd1, hd1]

private theorem angleForm_rotation (g : Circle) :
    Form.pullback (E := CircleModel) (fun z : Circle => g * z) angleForm = angleForm := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let I := 𝓘(ℝ,CircleModel)
  let φ : Circle → Circle := fun z => g * z
  let ι : Circle → ℂ := fun z => (z : ℂ)
  let K : ℂ →L[ℝ] ℂ := ((g : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hι : ContMDiff I 𝓘(ℝ,ℂ) ∞ ι := contMDiff_coe_sphere
  have hφ : ContMDiff I I ∞ φ := contMDiff_const.mul contMDiff_id
  have hEq : ι ∘ φ = K ∘ ι := by
    funext z
    exact Circle.coe_mul g z
  funext z
  let dφ : CircleModel →L[ℝ] CircleModel := mfderiv I I φ z
  let dι (q : Circle) : CircleModel →L[ℝ] ℂ := mfderiv I 𝓘(ℝ,ℂ) ι q
  have hD : (dι (φ z)).comp dφ = K.comp (dι z) := by
    have h1 : (mfderiv I 𝓘(ℝ,ℂ) (ι ∘ φ) z : CircleModel →L[ℝ] ℂ) =
        (dι (φ z)).comp dφ :=
      mfderiv_comp z (hι.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
    let diff (F : Circle → ℂ) : CircleModel →L[ℝ] ℂ := mfderiv I 𝓘(ℝ,ℂ) F z
    have h2 := congrArg diff hEq
    have h3 : (mfderiv I 𝓘(ℝ,ℂ) (K ∘ ι) z : CircleModel →L[ℝ] ℂ) =
        K.comp (dι z) := by
      have hK : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ K := K.contMDiff
      rw [mfderiv_comp z (hK.mdifferentiableAt (by simp))
        (hι.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, K.fderiv]
      rfl
    exact h1.symm.trans (h2.trans h3)
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : dι (φ z) (dφ (v 0)) = (g : ℂ) * dι z (v 0) :=
    congrArg (fun L : CircleModel →L[ℝ] ℂ => L (v 0)) hD
  change (star (ι (φ z)) * dι (φ z) (dφ (v 0))).im = (star (ι z) * dι z (v 0)).im
  rw [hv]
  have hcz : ι (φ z) = (g : ℂ) * ι z := Circle.coe_mul g z
  have hg : star (g : ℂ) * (g : ℂ) = (1 : ℂ) := by
    have hginv : ((g⁻¹ : Circle) : ℂ) = star (g : ℂ) := Circle.coe_inv_eq_conj g
    rw [← hginv, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  rw [hcz, star_mul]
  congr 1
  calc
    _ = (star (g : ℂ) * (g : ℂ)) * (star (ι z) * dι z (v 0)) := by ring
    _ = _ := by rw [hg,one_mul]

/-- First-factor circle rotation preserves the actual angle area form. -/
theorem firstRotation_isSymplectic : firstRotation.IsSymplectic torusAngularSymplecticForm := by
  intro g
  let f : Torus → Torus := firstRotation.action g
  let π₁ : Torus → Circle := Prod.fst
  let π₂ : Torus → Circle := Prod.snd
  let r : Circle → Circle := fun z => g * z
  have hI : 𝓘(ℝ,TorusModel) = (𝓘(ℝ,CircleModel)).prod (𝓘(ℝ,CircleModel)) :=
    modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)
  have h₁ : MDifferentiable 𝓘(ℝ,TorusModel) 𝓘(ℝ,CircleModel) π₁ := by
    rw [hI]
    exact mdifferentiable_fst
  have h₂ : MDifferentiable 𝓘(ℝ,TorusModel) 𝓘(ℝ,CircleModel) π₂ := by
    rw [hI]
    exact mdifferentiable_snd
  have h₀ : MDifferentiable 𝓘(ℝ,TorusModel) 𝓘(ℝ,TorusModel) f :=
    (firstRotation.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hr : MDifferentiable 𝓘(ℝ,CircleModel) 𝓘(ℝ,CircleModel) r :=
    (contMDiff_const.mul (contMDiff_id : ContMDiff 𝓘(ℝ,CircleModel) 𝓘(ℝ,CircleModel) ∞
      (id : Circle → Circle))).mdifferentiable (by simp)
  have hfst :
      Form.pullback (E := TorusModel) f (Form.pullback (E := TorusModel) π₁ angleForm) =
        Form.pullback (E := TorusModel) π₁ angleForm := by
    rw [← ch24_formPullback_comp h₀ h₁]
    change Form.pullback (E := TorusModel) (r ∘ π₁) angleForm = _
    rw [ch24_formPullback_comp h₁ hr, angleForm_rotation]
  have hsnd :
      Form.pullback (E := TorusModel) f (Form.pullback (E := TorusModel) π₂ angleForm) =
        Form.pullback (E := TorusModel) π₂ angleForm :=
    (ch24_formPullback_comp h₀ h₂ _).symm
  change Form.pullback (E := TorusModel) f
    (ch25WedgeOne (Form.pullback (E := TorusModel) π₁ angleForm)
      (Form.pullback (E := TorusModel) π₂ angleForm)) = angleArea
  rw [pullback_wedgeOne, hfst, hsnd]
  rfl

theorem firstRotation_symplectic_notHamiltonian :
    firstRotation_symplectic_notHamiltonianStatement :=
  ⟨torusAngularSymplecticForm, rfl, firstRotation_isSymplectic,
    firstRotation_notHamiltonian_of_angleArea _ rfl⟩

end CannasHarness.Smooth.Ch26TorusTranslation

#print axioms CannasHarness.Smooth.Ch26TorusTranslation.torusAngularSymplecticForm
#print axioms CannasHarness.Smooth.Ch26TorusTranslation.firstRotation_isSymplectic
#print axioms CannasHarness.Smooth.Ch26TorusTranslation.firstRotation_symplectic_notHamiltonian
