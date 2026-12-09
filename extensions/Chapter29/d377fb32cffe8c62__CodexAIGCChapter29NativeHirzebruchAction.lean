import CannasHarness.CodexAIGCChapter29NativeHirzebruchNormalize

/-! The actual quotient weights transported to the two real unit
spheres. First phase acts as the fiber Hopf phase; second phase acts
as the base Hopf phase and the degree-n diagonal fiber twist. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

open Set Metric Topology
open scoped Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "S₃" => ReebUnitSphere 1

def hirzDiagonalSphere (g h : Circle) (p : S₃) : S₃ :=
  hopfUnitPairPoint ((g:ℂ)*hopfCoord0 p) ((h:ℂ)*hopfCoord1 p) (by
    rw [Complex.normSq_mul,Complex.normSq_mul,g.normSq_coe,h.normSq_coe,one_mul,one_mul]
    exact hopfUnitNormSq p)

theorem hirzDiagonalSphere_0 (g h : Circle) (p : S₃) :
    hopfCoord0 (hirzDiagonalSphere g h p) = (g:ℂ)*hopfCoord0 p :=
  hopfUnitPairPoint_0 _ _ _

theorem hirzDiagonalSphere_1 (g h : Circle) (p : S₃) :
    hopfCoord1 (hirzDiagonalSphere g h p) = (h:ℂ)*hopfCoord1 p :=
  hopfUnitPairPoint_1 _ _ _

theorem hirzDiagonalSphere_eq_of_coords {p q : S₃}
    (h₀ : hopfCoord0 p = hopfCoord0 q) (h₁ : hopfCoord1 p = hopfCoord1 q) : p = q := by
  apply Subtype.ext
  apply complexCoordinates_injective 1
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

theorem hirzDiagonalSphere_one (p : S₃) : hirzDiagonalSphere 1 1 p = p := by
  apply hirzDiagonalSphere_eq_of_coords <;> simp [hirzDiagonalSphere_0,hirzDiagonalSphere_1]

theorem hirzDiagonalSphere_continuous :
    Continuous (fun v : (Circle × Circle) × S₃ ↦ hirzDiagonalSphere v.1.1 v.1.2 v.2) := by
  have hC : Continuous (fun g : Circle ↦ (g : ℂ)) := continuous_subtype_val
  have h₀ : Continuous (fun p : S₃ ↦ hopfCoord0 p) :=
    (continuous_apply (0 : Fin 2)).comp ((complexCoordinates_continuous 1).comp continuous_subtype_val)
  have h₁ : Continuous (fun p : S₃ ↦ hopfCoord1 p) :=
    (continuous_apply (1 : Fin 2)).comp ((complexCoordinates_continuous 1).comp continuous_subtype_val)
  have h : Continuous (fun v : (Circle × Circle) × S₃ ↦
      (![(v.1.1 : ℂ)*hopfCoord0 v.2,(v.1.2 : ℂ)*hopfCoord1 v.2] : HirzPair)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (hC.comp (continuous_fst.comp continuous_fst)).mul (h₀.comp continuous_snd)
    · exact (hC.comp (continuous_snd.comp continuous_fst)).mul (h₁.comp continuous_snd)
  exact ((realifyHopfCoordsCLM 1).continuous.comp h).subtype_mk _

/-- Literal transported formula on the two normalized spheres. -/
def hirzNormalizedScale (n : ℕ) (g : HirzTorus) (p : HirzSpheres) : HirzSpheres :=
  (hirzDiagonalSphere (g.1*g.2^n) g.1 p.1,hopfCircleScale 1 g.2 p.2)

private theorem hirzLevelSpheres_symm_coords (n : ℕ) (s : HirzSpheres) :
    ((hirzLevelSpheresHomeomorph n).symm s).val =
      (complexCoordinates 1 s.1.val,
        hirzRadial (hirzRadius n ⟨complexCoordinates 1 s.1.val,hopfUnitNormSq s.1⟩)
          (complexCoordinates 1 s.2.val)) := rfl

theorem hirzLevelSpheres_equivariant (n : ℕ) (g : HirzTorus) (s : HirzSpheres) :
    ((hirzLevelSpheresHomeomorph n).symm (hirzNormalizedScale n g s)).val =
      hirzScale n g ((hirzLevelSpheresHomeomorph n).symm s).val := by
  rw [hirzLevelSpheres_symm_coords,hirzLevelSpheres_symm_coords]
  let u := s.1
  let v := s.2
  let p := hirzDiagonalSphere (g.1*g.2^n) g.1 u
  let q := hopfCircleScale 1 g.2 v
  let r := hirzRadius n ⟨complexCoordinates 1 u.val,hopfUnitNormSq u⟩
  have hr : hirzRadius n ⟨complexCoordinates 1 p.val,hopfUnitNormSq p⟩ = r := by
    change Real.sqrt ((n:ℝ)+1-(n:ℝ)*Complex.normSq (hopfCoord0 p)) =
      Real.sqrt ((n:ℝ)+1-(n:ℝ)*Complex.normSq (hopfCoord0 u))
    have h : hopfCoord0 p = (((g.1*g.2^n : Circle):ℂ))*hopfCoord0 u :=
      hirzDiagonalSphere_0 _ _ _
    rw [h,Complex.normSq_mul,Circle.normSq_coe,one_mul]
  apply Prod.ext
  · funext i
    fin_cases i
    · exact hirzDiagonalSphere_0 _ _ _
    · exact hirzDiagonalSphere_1 _ _ _
  · change hirzRadial (hirzRadius n ⟨complexCoordinates 1 p.val,hopfUnitNormSq p⟩)
      (complexCoordinates 1 q.val) = _
    rw [hr]
    have hq : complexCoordinates 1 q.val = (g.2:ℂ) • complexCoordinates 1 v.val :=
      hopfCircleScale_coords 1 g.2 v
    rw [hq]
    funext i
    fin_cases i
    · change (r:ℂ)*((g.2:ℂ)*hopfCoord0 v) = (g.2:ℂ)*((r:ℂ)*hopfCoord0 v)
      exact mul_left_comm _ _ _
    · change (r:ℂ)*((g.2:ℂ)*hopfCoord1 v) = (g.2:ℂ)*((r:ℂ)*hopfCoord1 v)
      exact mul_left_comm _ _ _

theorem hirzNormalizedScale_action (n : ℕ) (g : HirzTorus) (z : HirzLevel n) :
    (hirzLevelSpheresHomeomorph n)
      ⟨hirzScale n g z.val,(hirzConstraint_scale n g z.val).trans z.property⟩ =
      hirzNormalizedScale n g ((hirzLevelSpheresHomeomorph n) z) := by
  apply (hirzLevelSpheresHomeomorph n).symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  rw [hirzLevelSpheres_equivariant,Homeomorph.symm_apply_apply]


end CannasHarness.Delzant.Ch29Hirzebruch
