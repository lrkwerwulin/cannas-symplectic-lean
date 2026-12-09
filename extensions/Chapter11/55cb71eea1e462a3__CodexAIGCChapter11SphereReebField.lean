import CannasHarness.CodexAIGCChapter11SphereReebFlow

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11Sphere

variable (n : ℕ)
local notation "S₀" => ReebUnitSphere n
local notation "M₀" => SphereModel n
local notation "I₀" => 𝓡 (2 * n + 1)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

private theorem initialDerivative (p : S₀) :
    mfderiv ((Iᵣ).prod I₀) I₀ (fun z : ℝ × S₀ ↦ rotate n z.1 z.2)
      (0,p) ((1 : ℝ),(0 : M₀)) = reebTangent n p := by
  let F := fun z : ℝ × S₀ ↦ rotate n z.1 z.2
  let G := fun t : ℝ ↦ (t,p)
  have hF := (rotate_contMDiff n).mdifferentiableAt (x := G 0) (by simp)
  have hG : MDifferentiableAt Iᵣ ((Iᵣ).prod I₀) G 0 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hc := mfderiv_comp (f := G) (g := F) 0 hF hG
  have hdG : mfderiv Iᵣ ((Iᵣ).prod I₀) G 0 (1 : ℝ) = ((1 : ℝ),(0 : M₀)) := by
    have hL : mfderiv Iᵣ ((Iᵣ).prod I₀) G 0 = ContinuousLinearMap.inl ℝ ℝ M₀ :=
      mfderiv_prod_left (I := Iᵣ) (I' := I₀)
    exact congrArg (fun L : ℝ →L[ℝ] ℝ × M₀ ↦ L 1) hL
  have h := congrArg (fun L : ℝ →L[ℝ] M₀ ↦ L 1) hc
  change mfderiv Iᵣ I₀ (fun s ↦ rotate n s p) 0 (1 : ℝ) =
    mfderiv ((Iᵣ).prod I₀) I₀ F (0,p) (mfderiv Iᵣ ((Iᵣ).prod I₀) G 0 (1 : ℝ)) at h
  rw [hdG] at h
  rw [← h]
  exact (rotate_integral n 0 p).trans
    (congrArg (fun q : S₀ ↦ (show M₀ from reebTangent n q)) (rotate_zero n p))

theorem reebTangent_smooth :
    ContMDiff I₀ (I₀).tangent ∞
      (fun p : S₀ ↦ (⟨p, reebTangent n p⟩ : TangentBundle I₀ S₀)) := by
  let F := fun z : ℝ × S₀ ↦ rotate n z.1 z.2
  let pair : S₀ → TangentBundle Iᵣ ℝ × TangentBundle I₀ S₀ :=
    fun p ↦ (⟨0,(1 : ℝ)⟩, ⟨p,(0 : M₀)⟩)
  have hzero : ContMDiff I₀ (I₀).tangent ∞ (fun p : S₀ ↦ (⟨p,(0 : M₀)⟩ : TangentBundle I₀ S₀)) := by
    change ContMDiff I₀ ((I₀).prod 𝓘(ℝ,M₀)) ∞ (Bundle.zeroSection M₀ (TangentSpace I₀ : S₀ → Type))
    exact Bundle.contMDiff_zeroSection ℝ (TangentSpace I₀ : S₀ → Type)
  have hpair : ContMDiff I₀ ((Iᵣ).tangent.prod (I₀).tangent) ∞ pair :=
    contMDiff_const.prodMk hzero
  have hmk := contMDiff_equivTangentBundleProd_symm
    (I := Iᵣ) (I' := I₀) (M := ℝ) (M' := S₀) (n := ∞)
  have hd := (rotate_contMDiff n).contMDiff_tangentMap (m := ∞) (by simp)
  apply (hd.comp (hmk.comp hpair)).congr
  intro p
  symm
  change (⟨rotate n 0 p,
      mfderiv ((Iᵣ).prod I₀) I₀ F (0,p) ((1 : ℝ),(0 : M₀))⟩ : TangentBundle I₀ S₀)
        = ⟨p, reebTangent n p⟩
  exact congrArg₂ (fun (q : S₀) (v : M₀) ↦ (⟨q,v⟩ : TangentBundle I₀ S₀))
    (rotate_zero n p) (initialDerivative n p)

/-- The genuine smooth field (R=2Jp) on the standard sphere. -/
def sphereReebField : SmoothVectorField M₀ S₀ :=
  ⟨reebTangent n, reebTangent_smooth n⟩

/-- The exact factor-two field is a Reeb field for the frozen contact form. -/
theorem sphereReebField_isReeb :
    IsReebVectorField (sphereAlpha n) (sphereReebField n) := by
  intro p
  exact ⟨reebTangent_alpha n p, reebTangent_dalpha n p⟩

end CannasHarness.Smooth.Ch11Sphere
