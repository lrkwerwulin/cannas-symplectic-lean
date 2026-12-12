import CannasHarness.Chapter05NativePlaneDisplacementAngle
import CannasHarness.Chapter05NativeFirstContactJordanLoop

/-! The actual Brouwer two-cycle displacement winding. An identity
path conjugates the two legs; both endpoint displacements are opposite
at each time. The real angular variations of both legs agree and are
half-odd-integers, so the genuine concatenated loop has odd winding. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05TwoCycleDisplacementWinding
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05IteratedTranslationArcIncidence Ch05NativeFirstContactJordanLoop

def displacementAngleAlong (g : Plane ≃ₜ Plane) {a b : Plane} (P : Path a b)
    (h : ∀ t, g (P t) ≠ P t) : C(I, TurnCircle) where
  toFun t := planeAngle (vectorBetween (P t) (g (P t)) (h t))
  continuous_toFun := planeAngle.continuous.comp
    (((g.continuous.comp P.continuous).sub P.continuous).subtype_mk
      (fun t => sub_ne_zero.mpr (h t)))

def angularConjugationFamily (g : Plane ≃ₜ Plane) {a b : Plane} (P : Path a b)
    (h : ∀ t, g (P t) ≠ P t)
    (A : I → Plane ≃ₜ Plane) (hA : Continuous (fun v : I × Plane => A v.1 v.2)) :
    C(I × I, TurnCircle) where
  toFun v := planeAngle (vectorBetween (A v.1 (P v.2)) (A v.1 (g (P v.2)))
    (fun he => h v.2 ((A v.1).injective he)))
  continuous_toFun := by
    have hp : Continuous (fun v : I × I => P v.2) := P.continuous.comp continuous_snd
    have hsrc : Continuous (fun v : I × I => A v.1 (P v.2)) :=
      hA.comp (continuous_fst.prodMk hp)
    have hdst : Continuous (fun v : I × I => A v.1 (g (P v.2))) :=
      hA.comp (continuous_fst.prodMk (g.continuous.comp hp))
    exact planeAngle.continuous.comp ((hdst.sub hsrc).subtype_mk
      (fun v => sub_ne_zero.mpr (fun he => h v.2 ((A v.1).injective he))))

private theorem translationArc_noFixed {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) : ∀ t, g (α t) ≠ α t := by
  intro t h
  have hm : α t ∈ range α ∩ g '' range α := ⟨mem_range_self t, α t, mem_range_self t, h⟩
  rw [hα.2.2.2.2] at hm
  rcases hm.1 with h₁ | h₁
  · change α t = p at h₁
    exact endpoint_ne_successor g α hα.1 ((h₁ ▸ h).symm)
  · change α t = g p at h₁
    exact endpoint_ne_successor g α hα.1 ((g.injective (h₁ ▸ h)).symm)

private theorem conjugate_half_difference {g : Plane ≃ₜ Plane} {p : Plane} (α : Path p (g p))
    (h : ∀ t, g (α t) ≠ α t) (h₂ : g (g p) = p)
    (A : I → Plane ≃ₜ Plane) (hA : Continuous (fun v : I × Plane => A v.1 v.2)) (t : I) :
    angularConjugationFamily g α h A hA (t, 1) -
      angularConjugationFamily g α h A hA (t, 0) = halfTurn := by
  have hp : g p ≠ p := by simpa only [α.source] using h 0
  let v := vectorBetween (A t p) (A t (g p)) (fun he => hp ((A t).injective he))
  have hv0 : angularConjugationFamily g α h A hA (t, 0) = planeAngle v := by
    change planeAngle (vectorBetween (A t (α 0)) (A t (g (α 0))) _) = planeAngle v
    apply congrArg planeAngle
    apply Subtype.ext
    change A t (g (α 0)) - A t (α 0) = A t (g p) - A t p
    rw [α.source]
  have hv1 : angularConjugationFamily g α h A hA (t, 1) = planeAngle (negativeVector v) := by
    change planeAngle (vectorBetween (A t (α 1)) (A t (g (α 1))) _) = planeAngle (negativeVector v)
    apply congrArg planeAngle
    apply Subtype.ext
    change A t (g (α 1)) - A t (α 1) = -(A t (g p) - A t p)
    rw [α.target, h₂]
    abel
  rw [hv1, hv0, planeAngle_neg, add_sub_cancel_left]

/-- For the exact Jordan loop from the two arms, the displacement
direction has odd integer winding. It is not a claim that the first
return of arbitrary length has already been given nonzero winding. -/
theorem actual_two_cycle_jordan_displacement_has_odd_winding
    {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)} (hα : TranslationArcAt m p α)
    (h₂ : g (g p) = p) (A : I → Plane ≃ₜ Plane)
    (hA : Continuous (fun v : I × Plane => A v.1 v.2))
    (hA0 : ∀ w, A 0 w = w) (hA1 : ∀ w, A 1 w = g w) :
    let B : Path (g p) p := (α.map g.continuous).cast rfl h₂.symm
    let L : Path p p := α.trans B
    ∃ (hL : ∀ t, g (L t) ≠ L t)
      (hclosed : displacementAngleAlong g L hL 0 = displacementAngleAlong g L hL 1)
      (k : ℤ), nativeWinding (displacementAngleAlong g L hL) hclosed = 2 * k + 1 := by
  let B : Path (g p) p := (α.map g.continuous).cast rfl h₂.symm
  let L : Path p p := α.trans B
  have h : ∀ t, g (α t) ≠ α t := translationArc_noFixed hα
  have hB : ∀ t, g (B t) ≠ B t := fun t he => h t (g.injective he)
  have hL : ∀ t, g (L t) ≠ L t := by
    intro t
    change g ((α.trans B) t) ≠ (α.trans B) t
    rw [Path.trans_apply]
    split_ifs with ht
    · exact h _
    · exact hB _
  let D := displacementAngleAlong g α h
  let E := displacementAngleAlong g B hB
  let W := displacementAngleAlong g L hL
  have hE0 : E 0 = D 1 := by
    change planeAngle (vectorBetween (B 0) (g (B 0)) _) =
      planeAngle (vectorBetween (α 1) (g (α 1)) _)
    apply congrArg planeAngle
    apply Subtype.ext
    change g (B 0) - B 0 = g (α 1) - α 1
    rw [B.source, α.target]
  have hE1 : E 1 = D 0 := by
    change planeAngle (vectorBetween (B 1) (g (B 1)) _) =
      planeAngle (vectorBetween (α 0) (g (α 0)) _)
    apply congrArg planeAngle
    apply Subtype.ext
    change g (B 1) - B 1 = g (α 0) - α 0
    rw [B.target, α.source]
  have hW : W 0 = W 1 := by
    change planeAngle (vectorBetween (L 0) (g (L 0)) _) =
      planeAngle (vectorBetween (L 1) (g (L 1)) _)
    apply congrArg planeAngle
    apply Subtype.ext
    change g (L 0) - L 0 = g (L 1) - L 1
    rw [L.source, L.target]
  let DP : Path (D 0) (D 1) :=
    { toFun := D, continuous_toFun := D.continuous, source' := rfl, target' := rfl }
  let EP : Path (D 1) (D 0) :=
    { toFun := E, continuous_toFun := E.continuous, source' := hE0, target' := hE1 }
  have hshape : W = pathCM (DP.trans EP) := by
    apply DFunLike.ext
    intro t
    change planeAngle (vectorBetween (L t) (g (L t)) _) = (DP.trans EP) t
    rw [Path.trans_apply DP EP t]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht]
      change planeAngle (vectorBetween (L t) (g (L t)) _) =
        planeAngle (vectorBetween (α _) (g (α _)) _)
      apply congrArg planeAngle
      apply Subtype.ext
      change g (L t) - L t = g (α _) - α _
      simp only [L, Path.trans_apply, dif_pos ht]
    · rw [dif_neg ht]
      change planeAngle (vectorBetween (L t) (g (L t)) _) =
        planeAngle (vectorBetween (B _) (g (B _)) _)
      apply congrArg planeAngle
      apply Subtype.ext
      change g (L t) - L t = g (B _) - B _
      simp only [L, Path.trans_apply, dif_neg ht]
  let C := angularConjugationFamily g α h A hA
  have hC0 : angularSlice C 0 = D := by
    ext s
    change planeAngle (vectorBetween (A 0 (α s)) (A 0 (g (α s))) _) =
      planeAngle (vectorBetween (α s) (g (α s)) _)
    apply congrArg planeAngle
    apply Subtype.ext
    change A 0 (g (α s)) - A 0 (α s) = g (α s) - α s
    rw [hA0, hA0]
  have hC1 : angularSlice C 1 = E := by
    ext s
    change planeAngle (vectorBetween (A 1 (α s)) (A 1 (g (α s))) _) =
      planeAngle (vectorBetween (B s) (g (B s)) _)
    apply congrArg planeAngle
    apply Subtype.ext
    change A 1 (g (α s)) - A 1 (α s) = g (g (α s)) - g (α s)
    rw [hA1, hA1]
  have hDelta (t : I) : C (t, 1) - C (t, 0) = halfTurn :=
    conjugate_half_difference α h h₂ A hA t
  have heq := angularVariation_family_constant_difference C (fun t => (hDelta t).trans (hDelta 0).symm) 0 1
  rw [hC0, hC1] at heq
  have hpj : ((angularVariation D : ℝ) : TurnCircle) = halfTurn := by
    rw [angularVariation_projects, ← hC0]
    exact hDelta 0
  have hzero : (((angularVariation D - 1 / 2 : ℝ) : ℝ) : TurnCircle) = 0 := by
    rw [AddCircle.coe_sub, hpj, halfTurn, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
  have hkr : (k : ℝ) = angularVariation D - 1 / 2 := by
    simpa only [zsmul_eq_mul, mul_one] using hk
  refine ⟨hL, hW, k, ?_⟩
  have hcast : (nativeWinding W hW : ℝ) = 2 * (k : ℝ) + 1 := by
    rw [nativeWinding_cast, hshape, angularVariation_trans]
    change angularVariation D + angularVariation E = 2 * (k : ℝ) + 1
    linarith
  exact_mod_cast hcast

#print axioms displacementAngleAlong
#print axioms actual_two_cycle_jordan_displacement_has_odd_winding
end CannasHarness.Ch05TwoCycleDisplacementWinding
