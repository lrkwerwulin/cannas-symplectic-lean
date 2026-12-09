import CannasHarness.CodexAIGCChapter25NativeHopfOutwardArea

/-! Differentiate the actual Hopf map between the two spheres, then
compare the pulled-back area with the exact original contact
differential. All ambient tangency equations come from the verified
manifold derivative of the inclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff InnerProductSpace BigOperators ComplexConjugate
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

local notation "S₃" => ReebUnitSphere 1
local notation "A₃" => ReebSphereAmbient 1
local notation "A₂" => HopfS2Ambient
local notation "V₃" => SphereModel 1
local notation "I₂" => 𝓡 2
local notation "I₃" => 𝓡 3
local notation "J₃" => 𝓘(ℝ,A₃)
local notation "J₂" => 𝓘(ℝ,A₂)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

local instance dimHopfDerivS2 : Fact (Module.finrank ℝ A₂ = 2+1) := ⟨by simp⟩
local instance dimHopfDerivS3 : Fact (Module.finrank ℝ A₃ = 3+1) := ⟨by simp⟩

abbrev hx₀ : A₃ →L[ℝ] ℝ := EuclideanSpace.proj (sphereXIndex 1 (0 : Fin 2))
abbrev hx₁ : A₃ →L[ℝ] ℝ := EuclideanSpace.proj (sphereXIndex 1 (1 : Fin 2))
abbrev hy₀ : A₃ →L[ℝ] ℝ := EuclideanSpace.proj (sphereYIndex 1 (0 : Fin 2))
abbrev hy₁ : A₃ →L[ℝ] ℝ := EuclideanSpace.proj (sphereYIndex 1 (1 : Fin 2))

private def qx (p : A₃) : ℝ := 2 * (hx₀ p * hx₁ p + hy₀ p * hy₁ p)
private def qy (p : A₃) : ℝ := 2 * (hx₀ p * hy₁ p - hy₀ p * hx₁ p)
private def qz (p : A₃) : ℝ := hx₀ p*hx₀ p+hy₀ p*hy₀ p-hx₁ p*hx₁ p-hy₁ p*hy₁ p

private theorem hopf_quad_x_eq (p : S₃) : (hopfSphereQuadratic p).val 0 = qx p.val := by
  rw [hopfSphereQuadratic_x]
  change 2 * (hopfOffDiagonal p).re = qx p.val
  simp [hopfOffDiagonal,qx,Complex.mul_re]
  rfl

private theorem hopf_quad_y_eq (p : S₃) : (hopfSphereQuadratic p).val 1 = qy p.val := by
  rw [hopfSphereQuadratic_y]
  change 2 * (hopfOffDiagonal p).im = qy p.val
  simp [hopfOffDiagonal,qy,Complex.mul_im]
  rfl

private theorem hopf_quad_z_eq (p : S₃) : (hopfSphereQuadratic p).val 2 = qz p.val := by
  rw [hopfSphereQuadratic_z]
  change hopfHeight p = qz p.val
  simp [hopfHeight,qz,Complex.normSq_apply,hopfCoord0,hopfCoord1,complexCoordinates]
  ring

/-- Intrinsic derivative followed by the genuine embedding of
the target tangent space. -/
def hopfQuadraticPush (p : S₃) (v : TangentSpace I₃ p) : A₂ :=
  mfderiv I₂ J₂ (fun u : HopfS2 ↦ u.val) (hopfSphereQuadratic p)
    (mfderiv I₃ I₂ hopfSphereQuadratic p v)

private theorem hopfQuadratic_component
    (p : S₃) (v : TangentSpace I₃ p) (i : Fin 3) (f : A₃ → ℝ)
    (hf : DifferentiableAt ℝ f p.val)
    (h : ∀ q : S₃, (hopfSphereQuadratic q).val i = f q.val) :
    hopfQuadraticPush p v i = fderiv ℝ f p.val (spherePush 1 p v) := by
  let a : HopfS2 → A₂ := fun q ↦ q.val
  let b : S₃ → A₃ := fun q ↦ q.val
  let c : A₂ →L[ℝ] ℝ := EuclideanSpace.proj i
  have hQ := hopfSphereQuadratic_contMDiff.mdifferentiableAt (x := p) (by simp)
  have ha : MDifferentiableAt I₂ J₂ a (hopfSphereQuadratic p) :=
    (contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt I₃ J₃ b p := (contMDiff_coe_sphere (m := ∞) (n := 3)).mdifferentiableAt (by simp)
  have heq : (c : A₂ → ℝ) ∘ (a ∘ hopfSphereQuadratic) = f ∘ b := funext h
  have hd := congrArg (fun G : S₃ → ℝ ↦ mfderiv I₃ Iᵣ G p v) heq
  rw [mfderiv_comp p c.differentiableAt.mdifferentiableAt (ha.comp p hQ),
    mfderiv_comp p ha hQ,mfderiv_comp p hf.mdifferentiableAt hb] at hd
  change c (hopfQuadraticPush p v) =
    fderiv ℝ f p.val (spherePush 1 p v)
  rw [ContinuousLinearMap.mfderiv_eq,mfderiv_eq_fderiv] at hd
  exact hd

theorem hopfQuadraticPush_x (p : S₃) (v : TangentSpace I₃ p) :
    let a := p.val
    let w := spherePush 1 p v
    hopfQuadraticPush p v 0 =
      2 * (hx₀ w * hx₁ a + hx₀ a * hx₁ w + hy₀ w * hy₁ a + hy₀ a * hy₁ w) := by
  dsimp only
  let a := p.val
  let w := spherePush 1 p v
  have h := (((hx₀.hasFDerivAt (x := a)).mul hx₁.hasFDerivAt).add
    ((hy₀.hasFDerivAt (x := a)).mul hy₁.hasFDerivAt)).const_mul (2:ℝ)
  rw [hopfQuadratic_component p v 0 qx h.differentiableAt hopf_quad_x_eq]
  have he := congrArg (fun l : A₃ →L[ℝ]ℝ ↦ l w) h.fderiv
  change fderiv ℝ qx a w = _ at he
  rw [he]
  simp only [smul_apply,add_apply,smul_eq_mul]
  ring

theorem hopfQuadraticPush_y (p : S₃) (v : TangentSpace I₃ p) :
    let a := p.val
    let w := spherePush 1 p v
    hopfQuadraticPush p v 1 =
      2 * (hx₀ w * hy₁ a + hx₀ a * hy₁ w - hy₀ w * hx₁ a - hy₀ a * hx₁ w) := by
  dsimp only
  let a := p.val
  let w := spherePush 1 p v
  have h := (((hx₀.hasFDerivAt (x := a)).mul hy₁.hasFDerivAt).sub
    ((hy₀.hasFDerivAt (x := a)).mul hx₁.hasFDerivAt)).const_mul (2:ℝ)
  rw [hopfQuadratic_component p v 1 qy h.differentiableAt hopf_quad_y_eq]
  have he := congrArg (fun l : A₃ →L[ℝ]ℝ ↦ l w) h.fderiv
  change fderiv ℝ qy a w = _ at he
  rw [he]
  simp only [smul_apply,add_apply,sub_apply,smul_eq_mul]
  ring

theorem hopfQuadraticPush_z (p : S₃) (v : TangentSpace I₃ p) :
    let a := p.val
    let w := spherePush 1 p v
    hopfQuadraticPush p v 2 =
      2 * (hx₀ a * hx₀ w + hy₀ a * hy₀ w - hx₁ a * hx₁ w - hy₁ a * hy₁ w) := by
  dsimp only
  let a := p.val
  let w := spherePush 1 p v
  have H₀ := hx₀.hasFDerivAt (x := a)
  have H₁ := hx₁.hasFDerivAt (x := a)
  have K₀ := hy₀.hasFDerivAt (x := a)
  have K₁ := hy₁.hasFDerivAt (x := a)
  have h := (((H₀.mul H₀).add (K₀.mul K₀)).sub (H₁.mul H₁)).sub (K₁.mul K₁)
  rw [hopfQuadratic_component p v 2 qz h.differentiableAt hopf_quad_z_eq]
  have he := congrArg (fun l : A₃ →L[ℝ]ℝ ↦ l w) h.fderiv
  change fderiv ℝ qz a w = _ at he
  rw [he]
  simp only [smul_apply,add_apply,sub_apply,smul_eq_mul]
  ring

/-- Actual equality of tensors over the original S³. This is a
cross-project comparison of the actual Hopf projection with the
already verified contact normalization, not an affine definition of
Fubini–Study or a comparison using a separate sphere map. -/
theorem hopfQuadratic_pullback_outwardArea :
    Form.pullback (E := V₃) hopfSphereQuadratic hopfOutwardArea =
      (4:ℝ) • Form.exteriorDerivative (sphereAlpha 1) := by
  funext p
  ext v
  let u := v 0
  let w := v 1
  have hpair : v = ![u,w] := by
    funext i
    fin_cases i <;> rfl
  rw [hpair]
  change Form.eval₂ (Form.pullback (E := V₃) hopfSphereQuadratic hopfOutwardArea) p u w =
    4 * Form.eval₂ (Form.exteriorDerivative (sphereAlpha 1)) p u w
  have hc := hopfOutwardArea_eval (hopfSphereQuadratic p)
    (mfderiv I₃ I₂ hopfSphereQuadratic p u) (mfderiv I₃ I₂ hopfSphereQuadratic p w)
  have he : Form.eval₂ (Form.pullback (E := V₃) hopfSphereQuadratic hopfOutwardArea) p u w =
      hopfOutwardAmbientArea (hopfSphereQuadratic p).val ![hopfQuadraticPush p u,hopfQuadraticPush p w] := by
    refine Eq.trans ?_ hc
    let L := mfderiv I₃ I₂ hopfSphereQuadratic p
    change hopfOutwardArea (hopfSphereQuadratic p) (L ∘ ![u,w]) =
      hopfOutwardArea (hopfSphereQuadratic p) ![L u,L w]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [he,hopfOutwardAmbientArea_eval,sphereAlpha_extDeriv]
  have hN : hx₀ p.val * hx₀ p.val + hx₁ p.val * hx₁ p.val +
      hy₀ p.val * hy₀ p.val + hy₁ p.val * hy₁ p.val = 1 := by
    have hh := hopfUnitNormSq p
    rw [Complex.normSq_apply,Complex.normSq_apply] at hh
    change hx₀ p.val * hx₀ p.val + hy₀ p.val * hy₀ p.val +
      (hx₁ p.val * hx₁ p.val + hy₁ p.val * hy₁ p.val) = 1 at hh
    linarith only [hh]
  let U := spherePush 1 p u
  let V := spherePush 1 p w
  have hover (a : A₃) :
      ⟪p.val,a⟫_ℝ = hx₀ p.val * hx₀ a + hx₁ p.val * hx₁ a +
        hy₀ p.val * hy₀ a + hy₁ p.val * hy₁ a := by
    rw [inner_coords,Fin.sum_univ_two]
    change hx₀ p.val*hx₀ a + hy₀ p.val*hy₀ a + (hx₁ p.val*hx₁ a + hy₁ p.val*hy₁ a) = _
    ring
  have hpU := (hover U).symm.trans (spherePush_orthogonal 1 p u)
  have hpV := (hover V).symm.trans (spherePush_orthogonal 1 p w)
  have hJ : ⟪quarterTurn 1 U,V⟫_ℝ = hx₀ U*hy₀ V-hy₀ U*hx₀ V+hx₁ U*hy₁ V-hy₁ U*hx₁ V := by
    rw [inner_quarterTurn,Fin.sum_univ_two]
    change hx₀ U*hy₀ V-hy₀ U*hx₀ V+(hx₁ U*hy₁ V-hy₁ U*hx₁ V) = _
    ring
  have hd := hopfQuadraticDetIdentity (hx₀ p.val) (hx₁ p.val) (hy₀ p.val) (hy₁ p.val)
    (hx₀ U) (hx₁ U) (hy₀ U) (hy₁ U) (hx₀ V) (hx₁ V) (hy₀ V) (hy₁ V)
  dsimp only at hd
  rw [hN,hpU,hpV] at hd
  rw [hopf_quad_x_eq,hopf_quad_y_eq,hopf_quad_z_eq,
    hopfQuadraticPush_x,hopfQuadraticPush_x,hopfQuadraticPush_y,hopfQuadraticPush_y,
    hopfQuadraticPush_z,hopfQuadraticPush_z,hJ]
  unfold qx qy qz
  simpa only [one_mul,mul_one,mul_zero,zero_mul,sub_zero,add_zero] using hd

end CannasHarness.Smooth.Ch25Hopf
