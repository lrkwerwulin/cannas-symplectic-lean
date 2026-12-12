import CannasHarness.CodexAIGCKahler

/-! The actual convex path in Cannas Theorem16.2 (Banyaga).
Joint native chart smoothness, closedness and nondegeneracy are derived,
not supplied. This module alone is not yet the global Moser theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch16BanyagaPencil
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

def pencil (w₀ w₁ : SymplecticForm E M) (t : ℝ) : Form E M 2 :=
  (1-t) • w₀.form+t • w₁.form

theorem pencil_inChart (w₀ w₁ : SymplecticForm E M) (t : ℝ) (p : M) (y : E) :
    (pencil w₀ w₁ t).inChart p y =
      (1-t) • w₀.form.inChart p y+t • w₁.form.inChart p y := by
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

theorem pencil_pair (w₀ w₁ : SymplecticForm E M) (t : ℝ) (p : M) (u v : E) :
    Form.eval₂ (pencil w₀ w₁ t) p u v =
      (1-t)*Form.eval₂ w₀.form p u v+t*Form.eval₂ w₁.form p u v := rfl

theorem pencil_smooth (w₀ w₁ : SymplecticForm E M) (t : ℝ) :
    (pencil w₀ w₁ t).IsSmooth := by
  intro p
  have h := ((w₀.isSymplectic.1 p).const_smul (1-t)).add
    ((w₁.isSymplectic.1 p).const_smul t)
  apply h.congr
  intro y hy
  exact pencil_inChart w₀ w₁ t p y

theorem pencil_joint_smooth (w₀ w₁ : SymplecticForm E M) (S : Set ℝ) :
    Form.IsSmoothFamily (pencil w₀ w₁) S := by
  intro p
  let U := (chartAt E p).target
  have h₀ : ContDiffOn ℝ ∞ (fun q : ℝ × E => w₀.form.inChart p q.2) (S ×ˢ U) :=
    (w₀.isSymplectic.1 p).comp contDiff_snd.contDiffOn (fun q hq => hq.2)
  have h₁ : ContDiffOn ℝ ∞ (fun q : ℝ × E => w₁.form.inChart p q.2) (S ×ˢ U) :=
    (w₁.isSymplectic.1 p).comp contDiff_snd.contDiffOn (fun q hq => hq.2)
  have hh : ContDiffOn ℝ ∞
      (fun q : ℝ × E => (1-q.1) • w₀.form.inChart p q.2+q.1 • w₁.form.inChart p q.2)
      (S ×ˢ U) :=
    (((contDiff_const.sub contDiff_fst).contDiffOn).smul h₀).add
      (contDiff_fst.contDiffOn.smul h₁)
  apply hh.congr
  intro q hq
  exact pencil_inChart w₀ w₁ q.1 p q.2

theorem pencil_closed (w₀ w₁ : SymplecticForm E M) (t : ℝ) :
    (pencil w₀ w₁ t).IsClosed := by
  intro p y hy
  have hU : UniqueDiffWithinAt ℝ (chartAt E p).target y :=
    (chartAt E p).open_target.uniqueDiffWithinAt hy
  have h₀ : DifferentiableWithinAt ℝ (w₀.form.inChart p) (chartAt E p).target y :=
    (w₀.isSymplectic.1 p y hy).differentiableWithinAt (by simp)
  have h₁ : DifferentiableWithinAt ℝ (w₁.form.inChart p) (chartAt E p).target y :=
    (w₁.isSymplectic.1 p y hy).differentiableWithinAt (by simp)
  have heq : (pencil w₀ w₁ t).inChart p =
      (1-t) • w₀.form.inChart p+t • w₁.form.inChart p :=
    funext (pencil_inChart w₀ w₁ t p)
  rw [heq,extDerivWithin_add hU (h₀.const_smul (1-t)) (h₁.const_smul t),
    extDerivWithin_smul (1-t) _ hU,extDerivWithin_smul t _ hU,
    w₀.isSymplectic.2.1 p y hy,w₁.isSymplectic.2.1 p y hy]
  simp

/-- Positivity comes from the actual two compatible metrics on the same
complex tangent endomorphism, not an assumed nondegenerate path. -/
theorem pencil_nondegenerate_of_compatible
    (w₀ w₁ : SymplecticForm E M) (J : AlmostComplexStructure E M)
    (h₀ : J.IsCompatible w₀) (h₁ : J.IsCompatible w₁)
    (t : ℝ) (ht : t∈timeInterval) :
    (pencil w₀ w₁ t).IsNondegenerate := by
  obtain ⟨g₀,hg₀⟩ := h₀
  obtain ⟨g₁,hg₁⟩ := h₁
  intro p u hu
  by_contra hzero
  have hpos₀ := (g₀.metric p).positive u hzero
  have hpos₁ := (g₁.metric p).positive u hzero
  have hleft : 0≤1-t := by linarith [ht.2]
  have hright : 0≤t := ht.1
  have hpos : 0<(1-t)*(g₀.metric p).bilinear u u+t*(g₁.metric p).bilinear u u := by
    by_cases hz : t=0
    · simpa only [hz,sub_zero,one_mul,zero_mul,add_zero] using hpos₀
    · have htpos : 0<t := lt_of_le_of_ne hright (Ne.symm hz)
      exact add_pos_of_nonneg_of_pos (mul_nonneg hleft hpos₀.le) (mul_pos htpos hpos₁)
  have he := hu (J.endomorphism p u)
  rw [pencil_pair,←hg₀ p u u,←hg₁ p u u] at he
  linarith

/-- The precise nondegenerate path needed by the book's Moser argument. -/
theorem pencil_isSymplectic_of_Kahler
    (w₀ w₁ : SymplecticForm E M) (J : AlmostComplexStructure E M)
    (h₀ : IsKahler J w₀) (h₁ : IsKahler J w₁)
    (t : ℝ) (ht : t∈timeInterval) :
    (pencil w₀ w₁ t).IsSymplectic :=
  ⟨pencil_smooth w₀ w₁ t,pencil_closed w₀ w₁ t,
    pencil_nondegenerate_of_compatible w₀ w₁ J h₀.compatible h₁.compatible t ht⟩

def pencilSymplectic
    (w₀ w₁ : SymplecticForm E M) (J : AlmostComplexStructure E M)
    (h₀ : IsKahler J w₀) (h₁ : IsKahler J w₁)
    (t : ℝ) (ht : t∈timeInterval) : SymplecticForm E M :=
  ⟨pencil w₀ w₁ t,pencil_isSymplectic_of_Kahler w₀ w₁ J h₀ h₁ t ht⟩

theorem pencil_endpoints (w₀ w₁ : SymplecticForm E M) :
    pencil w₀ w₁ 0=w₀.form ∧ pencil w₀ w₁ 1=w₁.form := by
  constructor <;> simp [pencil]

#print axioms pencil_smooth
#print axioms pencil_joint_smooth
#print axioms pencil_closed
#print axioms pencil_nondegenerate_of_compatible
#print axioms pencil_isSymplectic_of_Kahler
#print axioms pencil_endpoints
end CannasHarness.Smooth.Ch16BanyagaPencil
