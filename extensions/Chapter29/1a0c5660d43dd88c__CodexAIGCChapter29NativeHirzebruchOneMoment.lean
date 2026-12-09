import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneTopology

/-! Exact printed moment coordinates on the homogeneous incidence
model. They are ratios, so they are independent of both projective
representatives. The width factor is the original 2−|u₀|². -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

open Set Topology
open scoped BigOperators
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology

def hirzOneCoordWeight (n : ℕ) (i : Fin (n+1)) (p : HopfProjective n) : ℝ :=
  Complex.normSq (p.rep i) / (∑ j, Complex.normSq (p.rep j))

theorem hirzOneCoordWeight_mk (n : ℕ) (i : Fin (n+1)) (x : HopfCoords n) (hx : x ≠ 0) :
    hirzOneCoordWeight n i (Projectivization.mk ℂ x hx) =
      Complex.normSq (x i) / (∑ j, Complex.normSq (x j)) := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  unfold hirzOneCoordWeight
  rw [← ha]
  have h (j : Fin (n+1)) : Complex.normSq ((a • x : HopfCoords n) j) =
      Complex.normSq (a:ℂ)*Complex.normSq (x j) := Complex.normSq_mul _ _
  simp only [h]
  rw [← Finset.mul_sum]
  exact mul_div_mul_left _ _ (by simpa only [ne_eq,Complex.normSq_eq_zero] using a.ne_zero)

theorem hirzOneTriple_unit (p : HirzSpheres) :
    (∑ j, Complex.normSq (hirzOneTriple p j)) = 1 := by
  have hu := hopfUnitNormSq p.1
  have hv := hopfUnitNormSq p.2
  change Complex.normSq (hopfCoord0 p.1) + Complex.normSq (hopfCoord1 p.1) = 1 at hu
  change Complex.normSq (hopfCoord0 p.2) + Complex.normSq (hopfCoord1 p.2) = 1 at hv
  rw [Fin.sum_univ_three]
  change Complex.normSq (hopfCoord1 p.1*hopfCoord0 p.2) +
    Complex.normSq (hopfCoord1 p.1*hopfCoord1 p.2) + Complex.normSq (hopfCoord0 p.1) = 1
  rw [Complex.normSq_mul,Complex.normSq_mul,← mul_add,hv,mul_one,add_comm,hu]

/-- Exact residual moment coordinates in the book's polygon
normalization. For p=([x:y:z],[a:b]), put t=|z|²/(|x|²+|y|²+|z|²)
and β=|a|²/(|a|²+|b|²); the coordinates are ((2−t)β,t). -/
def hirzOneIncidenceMoment (p : HirzOneIncidence) : ℝ × ℝ :=
  let t := hirzOneCoordWeight 2 2 p.val.1
  ((2-t)*hirzOneCoordWeight 1 0 p.val.2,t)

theorem hirzOneIncidenceMoment_eq (q : HirzQuotient 1) :
    hirzQuotientMoment 1 q = hirzOneIncidenceMoment (hirzOneIncidenceHomeomorph q) := by
  induction q using Quotient.inductionOn with
  | _ z =>
    let p := (hirzLevelSpheresHomeomorph 1) z
    change hirzMomentCoords 1 z =
      hirzOneIncidenceMoment (hirzOneIncidenceHomeomorph (Quotient.mk (hirzOrbitRel 1) z))
    rw [hirzOneIncidenceHomeomorph_class]
    let x := hirzOneTriple p
    let v := complexCoordinates 1 p.2.val
    have hx : x ≠ 0 := hirzOneTriple_ne_zero p
    have hv : v ≠ 0 := by
      obtain ⟨i,hi⟩ := exists_hopfPivot 1 p.2
      exact fun he ↦ hi (congrFun he i)
    change (Complex.normSq (z.val.2 0),Complex.normSq (z.val.1 0)) =
      ((2-hirzOneCoordWeight 2 2 (Projectivization.mk ℂ x hx))*
          hirzOneCoordWeight 1 0 (Projectivization.mk ℂ v hv),
        hirzOneCoordWeight 2 2 (Projectivization.mk ℂ x hx))
    have hV : (∑ i, Complex.normSq (v i)) = 1 := by
      rw [Fin.sum_univ_two]
      exact hopfUnitNormSq p.2
    have hX : (∑ i, Complex.normSq (x i)) = 1 := hirzOneTriple_unit p
    rw [hirzOneCoordWeight_mk,hirzOneCoordWeight_mk,hX,hV,div_one,div_one]
    let u : HirzUnitPair := ⟨complexCoordinates 1 p.1.val,hopfUnitNormSq p.1⟩
    let R := hirzRadius 1 u
    have h : z.val = (u.val,hirzRadial R v) :=
      (congrArg Subtype.val ((hirzLevelSpheresHomeomorph 1).symm_apply_apply z)).symm
    rw [h]
    apply Prod.ext
    · change Complex.normSq ((R:ℂ)*v 0) = (2-Complex.normSq (hopfCoord0 p.1))*Complex.normSq (v 0)
      rw [Complex.normSq_mul,Complex.normSq_ofReal,← pow_two,show R = hirzRadius 1 u from rfl,
        hirzRadius_sq]
      norm_num [hirzWidth,u,hopfCoord0]
    · rfl

end CannasHarness.Delzant.Ch29Hirzebruch
