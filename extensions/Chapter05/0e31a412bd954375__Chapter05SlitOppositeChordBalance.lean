import CannasHarness.Chapter05NativeSlitPathHomotopy

/-! Shrink the moving reference on the actual terminal edge to the
slit midpoint, without ever permitting a coincident pair. This turns
the common half-chord angular variation into the ordinary angular
variation of the complementary arc. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05SlitOppositeChordBalance
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OrderedChordAngle Ch05LiteralSlitPolar Ch05NativeSlitPathHomotopy

def west : VectorPlane := (-1,0)
def east : VectorPlane := (1,0)

theorem west_ne_east : west ≠ east := by
  intro h
  have he := congrArg Prod.fst h
  norm_num [west,east] at he

theorem west_radius : slitRadius west = 1 := by
  simp [slitRadius,west,planeComplex,Complex.equivRealProdCLM_symm_apply]

theorem east_radius : slitRadius east = 1 := by
  simp [slitRadius,east,planeComplex,Complex.equivRealProdCLM_symm_apply]

theorem axisSlit_scale {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    {x : VectorPlane} (hx : x ∈ axisSlit) : r • x ∈ axisSlit := by
  obtain ⟨hy,hx⟩ := (axisSlit_mem_iff x).mp hx
  apply (axisSlit_mem_iff _).mpr
  change r*x.2 = 0 ∧ |r*x.1| ≤ 1
  rw [hy,mul_zero,abs_mul,abs_of_nonneg hr₀]
  exact ⟨rfl,(mul_le_mul_of_nonneg_left hx hr₀).trans (by simpa only [mul_one] using hr₁)⟩

theorem complement_path_ne_zero (P : Path east west)
    (hP : ∀ t, t ≠ 0 → t ≠ 1 → P t ∉ axisSlit) (t : I) : P t ≠ 0 := by
  intro h
  by_cases ht0 : t = 0
  · subst t
    rw [P.source] at h
    have hh := congrArg slitRadius h
    rw [east_radius] at hh
    simp [slitRadius] at hh
  by_cases ht1 : t = 1
  · subst t
    rw [P.target] at h
    have hh := congrArg slitRadius h
    rw [west_radius] at hh
    simp [slitRadius] at hh
  exact hP t ht0 ht1 (h ▸ zero_in_axisSlit)

theorem slit_and_complement_ne (E : Path west east) (P : Path east west)
    (hE : ∀ t,E t ∈ axisSlit)
    (hP : ∀ t,t ≠ 0 → t ≠ 1 → P t ∉ axisSlit) (t : I) : P t ≠ E t := by
  intro he
  by_cases ht0 : t = 0
  · subst t; rw [P.source,E.source] at he; exact west_ne_east he.symm
  by_cases ht1 : t = 1
  · subst t; rw [P.target,E.target] at he; exact west_ne_east he
  exact hP t ht0 ht1 (he ▸ hE t)

theorem slit_half_chord_angle_eq_position_angle
    (E : Path west east) (P : Path east west)
    (hE : ∀ t,E t ∈ axisSlit)
    (hP : ∀ t,t ≠ 0 → t ≠ 1 → P t ∉ axisSlit) :
    angularVariation (pairAngle E.toContinuousMap P.toContinuousMap (slit_and_complement_ne E P hE hP)) =
      angularVariation (positionAngle P.toContinuousMap (complement_path_ne_zero P hP)) := by
  let X : C(I × I,VectorPlane) := ⟨fun p => (1-(p.1 : ℝ)) • E p.2,
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (E.continuous.comp continuous_snd)⟩
  let Y : C(I × I,VectorPlane) := ⟨fun p => P p.2,P.continuous.comp continuous_snd⟩
  have hN (p : I × I) : Y p ≠ X p := by
    obtain ⟨w,t⟩ := p
    change P t ≠ (1-(w : ℝ)) • E t
    intro he
    by_cases ht0 : t = 0
    · subst t; rw [P.source,E.source] at he
      have hh := congrArg Prod.fst he
      change (1 : ℝ) = (1-(w : ℝ))*(-1) at hh
      linarith [w.2.2]
    by_cases ht1 : t = 1
    · subst t; rw [P.target,E.target] at he
      have hh := congrArg Prod.fst he
      change (-1 : ℝ) = (1-(w : ℝ))*1 at hh
      linarith [w.2.2]
    exact hP t ht0 ht1 (he ▸ axisSlit_scale (by linarith [w.2.2]) (by linarith [w.2.1]) (hE t))
  let A := pairAngleFamily X Y hN
  have hD (w : I) : A (w,1) - A (w,0) = halfTurn := by
    have h : A (w,1) =
        planeAngle (negativeVector (vectorBetween (X (w,0)) (Y (w,0)) (hN (w,0)))) := by
      apply congrArg planeAngle
      apply Subtype.ext
      change P 1 - (1-(w : ℝ)) • E 1 = -(P 0 - (1-(w : ℝ)) • E 0)
      rw [P.source,P.target,E.source,E.target]
      apply Prod.ext
      · change (-1 : ℝ) - (1-(w : ℝ))*1 = -(1-(1-(w : ℝ))*(-1)); ring
      · change (0 : ℝ) - (1-(w : ℝ))*0 = -(0-(1-(w : ℝ))*0); ring
    rw [h,planeAngle_neg]
    exact add_sub_cancel_left _ _
  have h := angularVariation_family_constant_difference A
    (fun w => (hD w).trans (hD 0).symm) 0 1
  have h0 : angularSlice A 0 =
      pairAngle E.toContinuousMap P.toContinuousMap (slit_and_complement_ne E P hE hP) := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change P t - (1-(0:ℝ)) • E t = P t - E t
    rw [sub_zero,one_smul]
  have h1 : angularSlice A 1 =
      positionAngle P.toContinuousMap (complement_path_ne_zero P hP) := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change P t - (1-(1:ℝ)) • E t = P t
    rw [sub_self,zero_smul,sub_zero]
  rwa [h0,h1] at h

theorem angularVariation_position_trans {a b c : VectorPlane} (P : Path a b) (Q : Path b c)
    (hP : ∀ t,P t ≠ 0) (hQ : ∀ t,Q t ≠ 0) (hPQ : ∀ t,(P.trans Q) t ≠ 0) :
    angularVariation (positionAngle (P.trans Q).toContinuousMap hPQ) =
      angularVariation (positionAngle P.toContinuousMap hP) +
        angularVariation (positionAngle Q.toContinuousMap hQ) := by
  let A := positionAngle P.toContinuousMap hP
  let B := positionAngle Q.toContinuousMap hQ
  have hab : A 1 = B 0 := by
    apply congrArg planeAngle
    apply Subtype.ext
    exact P.target.trans Q.source.symm
  let A' : Path (A 0) (A 1) :=
    {toFun := A,continuous_toFun := A.continuous,source' := rfl,target' := rfl}
  let B' : Path (A 1) (B 1) :=
    {toFun := B,continuous_toFun := B.continuous,source' := hab.symm,target' := rfl}
  have h : positionAngle (P.trans Q).toContinuousMap hPQ = pathCM (A'.trans B') := by
    ext t
    change planeAngle ⟨(P.trans Q) t,hPQ t⟩ = (A'.trans B') t
    rw [Path.trans_apply A' B' t]
    by_cases ht : (t:ℝ) ≤ 1/2
    · rw [dif_pos ht]
      apply congrArg planeAngle
      apply Subtype.ext
      simp only [Path.trans_apply,dif_pos ht]
      rfl
    · rw [dif_neg ht]
      apply congrArg planeAngle
      apply Subtype.ext
      simp only [Path.trans_apply,dif_neg ht]
      rfl
  rw [h,angularVariation_trans]
  rfl

/-- A coordinate-free winding number is not supplied here. This is
the comparison of the two actual complementary paths once their
orders around their embedded circles are known. -/
theorem common_slit_order_implies_equal_exterior_angle
    (J : C(TurnCircle,VectorPlane)) (hJ : Injective J)
    (g : VectorPlane ≃ₜ VectorPlane) (H : I → VectorPlane ≃ₜ VectorPlane)
    (hH : Continuous (fun p : I × VectorPlane => H p.1 p.2))
    (h0 : ∀ x,H 0 x=x) (h1 : ∀ x,H 1 x=g x)
    (E : Path west east) (P Q : Path east west)
    (hE : ∀ t,E t ∈ axisSlit)
    (hP : ∀ t,t ≠ 0 → t ≠ 1 → P t ∉ axisSlit)
    (hQ : ∀ t,t ≠ 0 → t ≠ 1 → Q t ∉ axisSlit)
    (l r l' r' : C(I,ℝ))
    (hg : ∀ t,0 < r t - l t ∧ r t - l t < 1)
    (hg' : ∀ t,0 < r' t - l' t ∧ r' t - l' t < 1)
    (h01 : l 1 = r 0) (h10 : r 1 = l 0 + 1)
    (h01' : l' 1 = r' 0) (h10' : r' 1 = l' 0 + 1)
    (hEl : ∀ t,J (l t : TurnCircle) = E t)
    (hPr : ∀ t,J (r t : TurnCircle) = P t)
    (hEl' : ∀ t,g (J (l' t : TurnCircle)) = E t)
    (hQr' : ∀ t,g (J (r' t : TurnCircle)) = Q t) :
    angularVariation (positionAngle P.toContinuousMap (complement_path_ne_zero P hP)) =
      angularVariation (positionAngle Q.toContinuousMap (complement_path_ne_zero Q hQ)) := by
  have hcP : orderedChord J hJ l r hg =
      pairAngle E.toContinuousMap P.toContinuousMap (slit_and_complement_ne E P hE hP) := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change J (r t : TurnCircle) - J (l t : TurnCircle) = P t - E t
    rw [hEl,hPr]
  have hcQ : orderedChord (postHomeomorph J g) (g.injective.comp hJ) l' r' hg' =
      pairAngle E.toContinuousMap Q.toContinuousMap (slit_and_complement_ne E Q hE hQ) := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change g (J (r' t : TurnCircle)) - g (J (l' t : TurnCircle)) = Q t - E t
    rw [hEl',hQr']
  calc
    _ = angularVariation (orderedChord J hJ l r hg) := by
      rw [hcP,slit_half_chord_angle_eq_position_angle E P hE hP]
    _ = angularVariation (halfChord J hJ) :=
      ordered_chord_variation_eq_halfChord J hJ l r hg h01 h10
    _ = angularVariation (halfChord (postHomeomorph J g) (g.injective.comp hJ)) :=
      halfChord_orientation_isotopy_invariant J hJ g H hH h0 h1
    _ = angularVariation (orderedChord (postHomeomorph J g) (g.injective.comp hJ) l' r' hg') :=
      (ordered_chord_variation_eq_halfChord _ _ l' r' hg' h01' h10').symm
    _ = _ := by rw [hcQ,slit_half_chord_angle_eq_position_angle E Q hE hQ]

#print axioms slit_half_chord_angle_eq_position_angle
#print axioms angularVariation_position_trans
#print axioms common_slit_order_implies_equal_exterior_angle
end CannasHarness.Ch05SlitOppositeChordBalance
