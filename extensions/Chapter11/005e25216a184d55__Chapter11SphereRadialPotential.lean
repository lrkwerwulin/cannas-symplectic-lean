import CannasHarness.Chapter11SphereRadialDiffeomorph

/-! # The exact printed radial pullback of the standard potential
The actual native derivative is computed, including the radial term.
That term vanishes in sigma, giving Phi* sigma=exp(tau) pi* alpha.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11SphereRadialPotential
open Ch11SphereRadialDiffeomorph Ch11LinearContactPotential Ch11SphereCoordinateComplex
  Ch11NativeSphereContact Ch11StandardSphereComplete
local instance dimFact (n : ℕ) : Fact (Module.finrank ℝ (ReebSphereAmbient n) = (2*n+1)+1) :=
  ⟨by simp [ReebSphereAmbient]⟩
local instance productCharts (n : ℕ) : ChartedSpace (Model n × ℝ) (ReebUnitSphere n × ℝ) := by
  change ChartedSpace (ModelProd (Model n) ℝ) (ReebUnitSphere n × ℝ)
  infer_instance
local instance modelProductSelf (n : ℕ) : ChartedSpace (Model n × ℝ) (Model n × ℝ) := chartedSpaceSelf _
local instance productSmooth (n : ℕ) : IsManifold 𝓘(ℝ,Model n × ℝ) ∞ (ReebUnitSphere n × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,Model n)) (I' := 𝓘(ℝ,ℝ)) (ReebUnitSphere n) ℝ

def outward (n : ℕ) (pt : ReebUnitSphere n × ℝ) : ReebSphereAmbient n := (radialOut n pt).val

theorem outward_smooth (n : ℕ) :
    ContMDiff 𝓘(ℝ,Model n × ℝ) 𝓘(ℝ,ReebSphereAmbient n) ∞ (outward n) := by
  have hi : ContMDiff 𝓘(ℝ,ReebSphereAmbient n) 𝓘(ℝ,ReebSphereAmbient n) ∞
      (Subtype.val : punctured n → ReebSphereAmbient n) := contMDiff_subtype_val
  have h : ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ReebSphereAmbient n) ∞ (outward n) :=
    hi.comp (radialOut_smooth n)
  rwa [← modelWithCornersSelf_prod] at h

private theorem outward_first (n : ℕ) (p : ReebUnitSphere n) (t : ℝ) (u : Model n) :
    mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,ReebSphereAmbient n) (fun q : ReebUnitSphere n => outward n (q,t)) p u =
      Real.exp (t/2) • push (n := 2*n+1) p u := by
  let C : ReebSphereAmbient n →L[ℝ] ReebSphereAmbient n := Real.exp (t/2) • ContinuousLinearMap.id ℝ _
  have hi : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,ReebSphereAmbient n) ∞
      (fun q : ReebUnitSphere n => q.val) := contMDiff_coe_sphere
  have hh := mfderiv_comp p C.differentiableAt.mdifferentiableAt (hi.mdifferentiableAt (by simp))
  have hv := DFunLike.congr_fun hh u
  rw [mfderiv_eq_fderiv,C.fderiv] at hv
  exact hv

private theorem outward_time (n : ℕ) (p : ReebUnitSphere n) (t r : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ReebSphereAmbient n) (fun s : ℝ => outward n (p,s)) t r =
      r • ((Real.exp (t/2)/2) • p.val) := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (s/2)) (Real.exp (t/2)/2) t := by
    simpa only [one_div,div_eq_mul_inv,one_mul,Function.comp_def,id_eq] using (Real.hasDerivAt_exp (t/2)).comp t ((hasDerivAt_id t).div_const 2)
  have hv : HasDerivAt (fun s : ℝ => outward n (p,s)) ((Real.exp (t/2)/2) • p.val) t := he.smul_const p.val
  rw [mfderiv_eq_fderiv,hv.hasFDerivAt.fderiv]
  rfl

/-- The actual full differential, not a supplied tangent formula. -/
theorem outward_derivative (n : ℕ) (pt : ReebUnitSphere n × ℝ) (v : Model n × ℝ) :
    mfderiv 𝓘(ℝ,Model n × ℝ) 𝓘(ℝ,ReebSphereAmbient n) (outward n) pt v =
      Real.exp (pt.2/2) • (push (n := 2*n+1) pt.1 v.1 + (v.2/2) • pt.1.val) := by
  have h := outward_smooth n
  rw [modelWithCornersSelf_prod] at h ⊢
  rw [mfderiv_prod_eq_add_apply (h.mdifferentiableAt (by simp)),outward_first,outward_time]
  simp only [smul_add,smul_smul,div_eq_mul_inv]
  module

def sphereAlpha (n : ℕ) : Form (Model n) (ReebUnitSphere n) 1 :=
  Form.pullback (fun p : ReebUnitSphere n => p.val) (reebSphereAmbientForm n)

def primitive (n : ℕ) : Form (Model n × ℝ) (ReebUnitSphere n × ℝ) 1 := fun pt =>
  Real.exp pt.2 • (Form.pullback (E := Model n × ℝ) (fun q : ReebUnitSphere n × ℝ => q.1) (sphereAlpha n)) pt

theorem primitive_eval (n : ℕ) (pt : ReebUnitSphere n × ℝ) (v : Model n × ℝ) :
    Form.eval₁ (primitive n) pt v = Real.exp pt.2 * ((1/2 : ℝ) *
      inner ℝ (complexOperator n pt.1.val) (push (n := 2*n+1) pt.1 v.1)) := by
  have hD : mfderiv 𝓘(ℝ,Model n × ℝ) 𝓘(ℝ,Model n)
      (Prod.fst : ReebUnitSphere n × ℝ → ReebUnitSphere n) pt = ContinuousLinearMap.fst ℝ (Model n) ℝ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  change Real.exp pt.2 * (sphereAlpha n pt.1).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,Model n × ℝ) 𝓘(ℝ,Model n) (Prod.fst : ReebUnitSphere n × ℝ → ReebUnitSphere n) pt) ![v] = _
  rw [hD]
  unfold sphereAlpha
  rw [ambientForm_eq_potential]
  rfl

/-- Exact original potential identity under the actual radial map. -/
theorem outward_pullback_sigma (n : ℕ) :
    Form.pullback (outward n) (reebSphereAmbientForm n) = primitive n := by
  funext pt
  apply ContinuousAlternatingMap.ext
  intro z
  have hz : z = ![z 0] := by
    funext i
    fin_cases i
    rfl
  rw [hz]
  change Form.eval₁ (Form.pullback (outward n) (reebSphereAmbientForm n)) pt (z 0) = Form.eval₁ (primitive n) pt (z 0)
  rw [primitive_eval,ambientForm_eq_potential]
  change (1/2 : ℝ) * inner ℝ (complexOperator n (outward n pt))
    (mfderiv 𝓘(ℝ,Model n × ℝ) 𝓘(ℝ,ReebSphereAmbient n) (outward n) pt (z 0)) = _
  rw [outward_derivative]
  change (1/2 : ℝ) * inner ℝ (complexOperator n (Real.exp (pt.2/2) • pt.1.val))
    (Real.exp (pt.2/2) • (push (n := 2*n+1) pt.1 (z 0).1 + ((z 0).2/2) • pt.1.val)) = _
  have hd : inner ℝ (complexOperator n pt.1.val) pt.1.val = 0 := by
    have h := complexOperator_skew n pt.1.val pt.1.val
    have hc : inner ℝ pt.1.val (complexOperator n pt.1.val) = inner ℝ (complexOperator n pt.1.val) pt.1.val := real_inner_comm _ _
    rw [hc] at h
    linarith
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,inner_add_right,real_inner_smul_right,hd]
  have he : Real.exp (pt.2/2) * Real.exp (pt.2/2) = Real.exp pt.2 := by
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith only [congrArg (fun r : ℝ => r * ((1/2 : ℝ) * inner ℝ (complexOperator n pt.1.val) (push (n := 2*n+1) pt.1 (z 0).1))) he]

#print axioms outward_pullback_sigma
end CannasHarness.Smooth.Ch11SphereRadialPotential
