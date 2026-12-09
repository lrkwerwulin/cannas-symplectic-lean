import CannasHarness.CodexAIGCChapter05BilliardVelocity

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

def graphTangentCoordinate (a : Plane) : Plane →L[ℝ] ℝ := innerSL ℝ a

def graphNormalVector (a : Plane) : Plane := -leftQuarterTurn a

@[simp] theorem graphTangentCoordinate_self (a : Plane) (ha : ‖a‖ = 1) :
    graphTangentCoordinate a a = 1 := by
  change ⟪a,a⟫_ℝ = 1
  rw [real_inner_self_eq_norm_sq,ha,one_pow]

@[simp] theorem graphTangentCoordinate_normal (a : Plane) :
    graphTangentCoordinate a (graphNormalVector a) = 0 := by
  change ⟪a,graphNormalVector a⟫_ℝ = 0
  rw [plane_inner_coords]
  simp only [graphNormalVector,PiLp.neg_apply,leftQuarterTurn_apply_zero,leftQuarterTurn_apply_one]
  ring

@[simp] theorem graphNormalCoordinate_tangent (a : Plane) :
    outwardDetNormal a a = 0 := by
  rw [outwardDetNormal_apply,chordDet]
  ring

@[simp] theorem graphNormalCoordinate_normal (a : Plane) (ha : ‖a‖ = 1) :
    outwardDetNormal a (graphNormalVector a) = 1 := by
  rw [outwardDetNormal_apply,chordDet]
  simp only [graphNormalVector,PiLp.neg_apply,leftQuarterTurn_apply_zero,leftQuarterTurn_apply_one]
  have hh := real_inner_self_eq_norm_sq a
  rw [ha,one_pow,plane_inner_coords] at hh
  linarith

theorem graphCoordinates_injective (a : Plane) (ha : ‖a‖ = 1) {u v : Plane}
    (h₁ : graphTangentCoordinate a u = graphTangentCoordinate a v)
    (h₂ : outwardDetNormal a u = outwardDetNormal a v) : u = v := by
  apply eq_of_tangential_normal_eq a u v ha
  · change ⟪a,u⟫_ℝ = ⟪a,v⟫_ℝ at h₁
    calc
      ⟪u,a⟫_ℝ = ⟪a,u⟫_ℝ := real_inner_comm _ _
      _ = ⟪a,v⟫_ℝ := h₁
      _ = ⟪v,a⟫_ℝ := real_inner_comm _ _
  · simpa only [outwardDetNormal_apply] using h₂

theorem graphTangentCoordinate_linearPair (a : Plane) (ha : ‖a‖ = 1) (x y : ℝ) :
    graphTangentCoordinate a (x • a + y • graphNormalVector a) = x := by
  rw [map_add,map_smul,map_smul,graphTangentCoordinate_self a ha,graphTangentCoordinate_normal]
  simp

theorem graphNormalCoordinate_linearPair (a : Plane) (ha : ‖a‖ = 1) (x y : ℝ) :
    outwardDetNormal a (x • a + y • graphNormalVector a) = y := by
  rw [map_add,map_smul,map_smul,graphNormalCoordinate_tangent,graphNormalCoordinate_normal a ha]
  simp

/-- Signed height from the supplied transverse frontier graph, in actual
Euclidean tangent/normal coordinates centered at the actual point. -/
def graphSignedHeight (p a : Plane) (g : ℝ → ℝ) (q : Plane) : ℝ :=
  outwardDetNormal a (q-p) - g (graphTangentCoordinate a (q-p))

theorem graphSignedHeight_base (p a : Plane) (g : ℝ → ℝ) (hg : g 0 = 0) :
    graphSignedHeight p a g p = 0 := by simp only [graphSignedHeight,sub_self,map_zero,hg]

theorem graphSignedHeight_continuous (p a : Plane) (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous (graphSignedHeight p a g) :=
  ((outwardDetNormal a).continuous.comp (continuous_id.sub continuous_const)).sub
    (hg.comp ((graphTangentCoordinate a).continuous.comp (continuous_id.sub continuous_const)))

/-- Exact normalized derivative in the outward direction, not just a
nonzero functional. The graph has zero tangent slope at its base point. -/
theorem graphSignedHeight_hasFDerivAt (p a : Plane) (g : ℝ → ℝ) (hg : HasDerivAt g 0 0) :
    HasFDerivAt (graphSignedHeight p a g) (outwardDetNormal a) p := by
  have hshift : HasFDerivAt (fun q : Plane ↦ q-p) (ContinuousLinearMap.id ℝ Plane) p :=
    (hasFDerivAt_id p).sub_const p
  have ht : HasFDerivAt (fun q ↦ graphTangentCoordinate a (q-p)) (graphTangentCoordinate a) p := by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using
      (graphTangentCoordinate a).hasFDerivAt.comp p hshift
  have hn : HasFDerivAt (fun q ↦ outwardDetNormal a (q-p)) (outwardDetNormal a) p := by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using
      (outwardDetNormal a).hasFDerivAt.comp p hshift
  have hG : HasFDerivAt g (0 : ℝ →L[ℝ] ℝ) (graphTangentCoordinate a (p-p)) := by
    simpa using hg.hasFDerivAt
  change HasFDerivAt ((fun q ↦ outwardDetNormal a (q-p)) -
    (fun q ↦ g (graphTangentCoordinate a (q-p)))) (outwardDetNormal a) p
  simpa only [ContinuousLinearMap.zero_comp,sub_zero,Function.comp_def] using hn.sub (hG.comp p ht)

def graphShearMap (p a : Plane) (g : ℝ → ℝ) (q : Plane) : ℝ × ℝ :=
  (graphTangentCoordinate a (q-p),graphSignedHeight p a g q)

def graphShearInv (p a : Plane) (g : ℝ → ℝ) (q : ℝ × ℝ) : Plane :=
  p + (q.1 • a + (q.2 + g q.1) • graphNormalVector a)

theorem graphShearMap_inverse (p a : Plane) (g : ℝ → ℝ) (ha : ‖a‖ = 1)
    (q : ℝ × ℝ) : graphShearMap p a g (graphShearInv p a g q) = q := by
  have hq : graphShearInv p a g q - p =
      q.1 • a + (q.2 + g q.1) • graphNormalVector a := by unfold graphShearInv; abel
  unfold graphShearMap graphSignedHeight
  rw [hq,graphTangentCoordinate_linearPair a ha,graphNormalCoordinate_linearPair a ha,
    add_sub_cancel_right]

theorem graphShearInv_inverse (p a : Plane) (g : ℝ → ℝ) (ha : ‖a‖ = 1)
    (q : Plane) : graphShearInv p a g (graphShearMap p a g q) = q := by
  let x := graphTangentCoordinate a (q-p)
  let y := outwardDetNormal a (q-p)
  have hb : x • a + y • graphNormalVector a = q-p := by
    apply graphCoordinates_injective a ha
    · exact graphTangentCoordinate_linearPair a ha x y
    · exact graphNormalCoordinate_linearPair a ha x y
  change p + (x • a + (y - g x + g x) • graphNormalVector a) = q
  rw [sub_add_cancel,hb]
  abel

/-- Actual globally extended shear homeomorphism; restriction to a small
rectangle is the local graph chart needed for the side argument. -/
def graphShearHomeomorph (p a : Plane) (g : ℝ → ℝ) (ha : ‖a‖ = 1) (hg : Continuous g) :
    Plane ≃ₜ ℝ × ℝ where
  toFun := graphShearMap p a g
  invFun := graphShearInv p a g
  left_inv := graphShearInv_inverse p a g ha
  right_inv := graphShearMap_inverse p a g ha
  continuous_toFun := ((graphTangentCoordinate a).continuous.comp
    (continuous_id.sub continuous_const)).prodMk (graphSignedHeight_continuous p a g hg)
  continuous_invFun := continuous_const.add ((continuous_fst.smul continuous_const).add
    ((continuous_snd.add (hg.comp continuous_fst)).smul continuous_const))

theorem graphShearHomeomorph_base (p a : Plane) (g : ℝ → ℝ) (ha : ‖a‖ = 1)
    (hg : Continuous g) (hg₀ : g 0 = 0) :
    graphShearHomeomorph p a g ha hg p = (0,0) := by
  change graphShearMap p a g p = (0,0)
  simp only [graphShearMap,graphSignedHeight,sub_self,map_zero,hg₀]

end CannasHarness.Smooth.Ch05Billiard
