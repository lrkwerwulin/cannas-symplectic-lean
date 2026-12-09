import CannasHarness.CodexAIGCChapter11SphereReebLinear

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold InnerProductSpace
open Set Filter Topology Metric

namespace CannasHarness.Smooth.Ch11Sphere

abbrev SphereModel (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n + 1))

variable (n : ℕ)
local notation "A₀" => ReebSphereAmbient n
local notation "S₀" => ReebUnitSphere n
local notation "M₀" => SphereModel n
local notation "I₀" => 𝓡 (2 * n + 1)
local notation "I₁" => 𝓘(ℝ, ReebSphereAmbient n)

local instance dimSphereAmbient : Fact (Module.finrank ℝ A₀ = (2 * n + 1) + 1) :=
  ⟨by simp⟩

/-- The original sphere contact form, with no coordinate or scalar modification. -/
def sphereAlpha : Form M₀ S₀ 1 :=
  Form.pullback (E := M₀) (fun p : S₀ ↦ p.val) (reebSphereAmbientForm n)

/-- The derivative of the actual stereographic unit sphere's inclusion into the ambient space. -/
def spherePush (p : S₀) : TangentSpace I₀ p →L[ℝ] A₀ :=
  mfderiv I₀ I₁ (fun q : S₀ ↦ q.val) p

theorem spherePush_injective (p : S₀) : Function.Injective (spherePush n p) :=
  mfderiv_coe_sphere_injective (n := 2 * n + 1) p

theorem spherePush_orthogonal (p : S₀) (v : TangentSpace I₀ p) :
    ⟪p.val,spherePush n p v⟫_ℝ = 0 := by
  have h : spherePush n p v ∈ (ℝ ∙ p.val)ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := 2 * n + 1) p]
    exact ⟨v,rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp h

theorem exists_reebTangent (p : S₀) :
    ∃ v : TangentSpace I₀ p, spherePush n p v = (2 : ℝ) • quarterTurn n p.val := by
  have h : (2 : ℝ) • quarterTurn n p.val ∈ (ℝ ∙ p.val)ᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_smul_right, real_inner_comm, inner_quarterTurn_self, mul_zero]
  rw [← range_mfderiv_coe_sphere (n := 2 * n + 1) p] at h
  exact h

/-- The unique genuine tangent vector projecting to (2Jp), not an
ambient vector relabeled as a tangent vector. -/
def reebTangent (p : S₀) : TangentSpace I₀ p :=
  Classical.choose (exists_reebTangent n p)

theorem reebTangent_push (p : S₀) :
    spherePush n p (reebTangent n p) = (2 : ℝ) • quarterTurn n p.val :=
  Classical.choose_spec (exists_reebTangent n p)

theorem sphereAlpha_eval (p : S₀) (v : TangentSpace I₀ p) :
    Form.eval₁ (sphereAlpha n) p v =
      (1 / 2 : ℝ) * ⟪quarterTurn n p.val,spherePush n p v⟫_ℝ :=
  sigma_eval n p.val (spherePush n p v)

/-- The first Reeb equation, including the book's exact factor two. -/
theorem reebTangent_alpha (p : S₀) : Form.eval₁ (sphereAlpha n) p (reebTangent n p) = 1 := by
  rw [sphereAlpha_eval, reebTangent_push, real_inner_smul_right, inner_quarterTurn_quarterTurn,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.property]
  norm_num

/-- The actual intrinsic exterior derivative is the pullback of the ambient
one, computed in the sphere chart and transported by the actual derivative. -/
theorem sphereAlpha_extDeriv (p : S₀) (u v : TangentSpace I₀ p) :
    Form.eval₂ (Form.exteriorDerivative (sphereAlpha n)) p u v =
      ⟪quarterTurn n (spherePush n p u),spherePush n p v⟫_ℝ := by
  let c := chartAt M₀ p
  let y := c p
  let f := fun z : S₀ ↦ z.val
  let g := f ∘ c.symm
  have hp : p ∈ c.source := mem_chart_source M₀ p
  have hy : y ∈ c.target := c.map_source hp
  have hcy : c.symm y = p := c.left_inv hp
  have hf : ContMDiff I₀ I₁ ∞ f := contMDiff_coe_sphere
  have hcs (z : M₀) (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ,M₀) I₀ ∞ c.symm z :=
    (contMDiffOn_chart_symm (I := I₀) z hz).contMDiffAt (c.open_target.mem_nhds hz)
  have hg : ContDiffAt ℝ ∞ g y := (hf.contMDiffAt.comp y (hcs y hy)).contDiffAt
  have hdg (z : M₀) (hz : z ∈ c.target) :
      fderiv ℝ g z = (spherePush n (c.symm z)).comp (mfderiv 𝓘(ℝ,M₀) I₀ c.symm z) := by
    have h := mfderiv_comp (f := c.symm) (g := f) z
      (hf.mdifferentiableAt (by simp)) ((hcs z hz).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hNear : Form.inChart (sphereAlpha n) p =ᶠ[𝓝 y]
      (fun z ↦ (ambientSigma n (g z)).compContinuousLinearMap (fderiv ℝ g z)) := by
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    rw [hdg z hz]
    ext vals
    rfl
  have hExt :
      extDerivWithin (Form.inChart (sphereAlpha n) p) c.target y =
        (extDeriv (ambientSigma n) (g y)).compContinuousLinearMap (fderiv ℝ g y) := by
    rw [extDerivWithin, fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
    change extDeriv (Form.inChart (sphereAlpha n) p) y = _
    rw [hNear.extDeriv_eq, extDeriv_pullback (sigma_differentiable n (g y)) hg (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)]
  have hc : ContMDiffAt I₀ 𝓘(ℝ,M₀) ∞ c p :=
    (contMDiffOn_chart (I := I₀) p hp).contMDiffAt (c.open_source.mem_nhds hp)
  have hSame : g ∘ c =ᶠ[𝓝 p] f := by
    filter_upwards [c.open_source.mem_nhds hp] with z hz
    exact congrArg f (c.left_inv hz)
  have hComp : (fderiv ℝ g y).comp (mfderiv I₀ 𝓘(ℝ,M₀) c p) = spherePush n p := by
    have h := mfderiv_comp (g := g) (f := c) p
      (hg.differentiableAt (by simp)).mdifferentiableAt (hc.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact h.symm.trans (hSame.mfderiv_eq (I := I₀) (I' := I₁))
  change extDerivWithin (Form.inChart (sphereAlpha n) p) c.target y
    (fun i ↦ (mfderiv I₀ 𝓘(ℝ,M₀) c p) (![u,v] i)) = _
  rw [hExt]
  change extDeriv (ambientSigma n) (g y) (fun i ↦
    ((fderiv ℝ g y).comp (mfderiv I₀ 𝓘(ℝ,M₀) c p)) (![u,v] i)) = _
  rw [hComp]
  have hTwo : (fun i ↦ spherePush n p (![u,v] i)) =
      ![spherePush n p u,spherePush n p v] := by
    funext i; fin_cases i <;> rfl
  rw [hTwo, sigma_extDeriv_eval]

/-- The Reeb contraction vanishes against every actual sphere tangent vector. -/
theorem reebTangent_dalpha (p : S₀) (v : TangentSpace I₀ p) :
    Form.eval₂ (Form.exteriorDerivative (sphereAlpha n)) p (reebTangent n p) v = 0 := by
  rw [sphereAlpha_extDeriv, reebTangent_push, map_smul, quarterTurn_sq,
    real_inner_smul_left, inner_neg_left, spherePush_orthogonal, neg_zero, mul_zero]

end CannasHarness.Smooth.Ch11Sphere
