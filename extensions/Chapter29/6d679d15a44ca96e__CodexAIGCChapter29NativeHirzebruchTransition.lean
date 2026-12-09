import CannasHarness.CodexAIGCChapter29NativeHirzebruchBundle
import CannasHarness.CodexAIGCChapter25NativeHopfTransition

/-! The actual two affine trivializations of the weighted
Hirzebruch quotient glue by a projective power of the genuine Hopf
transition. No manifold or symplectic structure is stipulated. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

open Set Metric Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology

local notation "S₃" => ReebUnitSphere 1
local notation "CP₁" => HopfProjective 1
local notation "πₕ" => hopfProjectivization 1

/-- Genuine covering by the two affine-domain preimages. -/
theorem hirzBundleOpens_cover (n : ℕ) (q : HirzQuotient n) :
    ∃ i : Fin 2, q ∈ hirzBundleOpen n i :=
  hopfAffineDomains_cover 1 (hirzBase n q)

/-- One circle acts diagonally on the first homogeneous coordinate
of the actual projective fiber. -/
def hirzProjectiveTwist (n : ℕ) (g : Circle) (p : CP₁) : CP₁ :=
  πₕ (hirzTwist n g (normalizeHopfRaw 1 ⟨p.rep,p.rep_nonzero⟩))

private theorem hirzTwist_commutes (n : ℕ) (a g : Circle) (s : S₃) :
    hirzTwist n g (hopfCircleScale 1 a s) =
      hopfCircleScale 1 a (hirzTwist n g s) := by
  unfold hirzTwist
  apply hirzDiagonalSphere_eq_of_coords
  · simp only [hirzDiagonalSphere_0,hirzCoord_scale_0,mul_left_comm]
  · simp only [hirzDiagonalSphere_1,hirzCoord_scale_1,Circle.coe_one,one_mul]

theorem hirzProjectiveTwist_proj (n : ℕ) (g : Circle) (s : S₃) :
    hirzProjectiveTwist n g (πₕ s) = πₕ (hirzTwist n g s) := by
  let r := normalizeHopfRaw 1 ⟨(πₕ s).rep,(πₕ s).rep_nonzero⟩
  obtain ⟨a,ha⟩ := (hopfProjection_eq_iff_circleOrbit 1 s r).1
    (sphereFromProj_projects (πₕ s)).symm
  change πₕ (hirzTwist n g r) = _
  rw [← ha,hirzTwist_commutes,hopfCircleScale_projects]

theorem hirzProjectiveTwist_continuous (n : ℕ) :
    Continuous (fun z : Circle × CP₁ ↦ hirzProjectiveTwist n z.1 z.2) := by
  let f : Circle × S₃ → Circle × CP₁ := Prod.map id πₕ
  have h : IsOpenQuotientMap f := IsOpenQuotientMap.id.prodMap hirzHopfProjection_isOpenQuotient
  apply h.isQuotientMap.continuous_iff.2
  have he : (fun z : Circle × CP₁ ↦ hirzProjectiveTwist n z.1 z.2) ∘ f =
      fun z : Circle × S₃ ↦ πₕ (hirzTwist n z.1 z.2) :=
    funext (fun z ↦ hirzProjectiveTwist_proj n z.1 z.2)
  rw [he]
  let t : Circle × S₃ → S₃ := fun z ↦ hirzTwist n z.1 z.2
  have ht : Continuous t := hirzTwist_continuous n
  have hcont : Continuous (πₕ ∘ t) := (hopfProjection_continuous 1).comp ht
  exact hcont

/-- The actual original base point on the overlap of the two
affine charts, regarded in both open subsets. -/
abbrev hirzBundleBaseOverlap (i j : Fin 2) :=
  {b : hopfAffineDomain 1 i // b.val ∈ hopfAffineDomain 1 j}

def hirzBundleTransitionPhase (i j : Fin 2) (b : hirzBundleBaseOverlap i j) : Circle :=
  hopfPhase 1 j ⟨hirzBaseSection i b.val,by
    apply (hopfAffineDomain_proj 1 j _).1
    rw [hirzBaseSection_projects]
    exact b.property⟩

theorem hirzBundleTransitionPhase_continuous (i j : Fin 2) :
    Continuous (hirzBundleTransitionPhase i j) :=
  (hopfPhase_contMDiff 1 j).continuous.comp
    (((hirzBaseSection_continuous i).comp continuous_subtype_val).subtype_mk _)

private def hirzBundleHopfOverlap (i j : Fin 2) (b : hirzBundleBaseOverlap i j) :
    hopfOverlap 1 i j :=
  ⟨hopfAffineCoordinates 1 i b.val.val,by
    change hopfFromAffine 1 i (hopfAffineCoordinates 1 i b.val.val) ∈ hopfAffineDomain 1 j
    rw [hopfFromAffine_affineCoordinates 1 i b.val.val b.val.property]
    exact b.property⟩

/-- Literal unit phase of the nonzero target pivot on every
overlap. For the two opposite pivots this is the phase of the
nonzero affine coordinate. -/
theorem hirzBundleTransitionPhase_formula (i j : Fin 2) (b : hirzBundleBaseOverlap i j) :
    (hirzBundleTransitionPhase i j b : ℂ) =
      hopfAffineHom 1 i (hopfAffineCoordinates 1 i b.val.val) j /
        (‖hopfAffineHom 1 i (hopfAffineCoordinates 1 i b.val.val) j‖ : ℂ) :=
  hopfTransitionPhase_formula 1 i j (hirzBundleHopfOverlap i j b)

def hirzBundleOverlapLift (n : ℕ) (i j : Fin 2) (b : hirzBundleBaseOverlap i j) (p : CP₁) :
    hirzBundleOpen n j :=
  ⟨(hirzBundleBack n i (b.val,p)).val,by
    have h := hirzBundleTrivialization_projects n i (hirzBundleBack n i (b.val,p))
    have he : hirzBundleTrivialization n i (hirzBundleBack n i (b.val,p)) =
      (b.val,p) := (hirzBundleTrivialization n i).apply_symm_apply _
    rw [he] at h
    change hirzBase n (hirzBundleBack n i (b.val,p)).val ∈ hopfAffineDomain 1 j
    rw [← h]
    exact b.property⟩

theorem hirzBundleOverlapLift_continuous (n : ℕ) (i j : Fin 2) :
    Continuous (fun z : hirzBundleBaseOverlap i j × CP₁ ↦ hirzBundleOverlapLift n i j z.1 z.2) := by
  refine (continuous_subtype_val.comp ((hirzBundleBack_continuous n i).comp ?_)).subtype_mk _
  exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

/-- The overlap of the genuine quotient trivializations is the
power twist by the inverse phase of the source section in the
target chart. This equality identifies the actual gluing. -/
theorem hirzBundleTransition_formula (n : ℕ) (i j : Fin 2) (b : hirzBundleBaseOverlap i j)
    (p : CP₁) :
    hirzBundleTrivialization n j (hirzBundleOverlapLift n i j b p) =
      (⟨b.val.val,b.property⟩,hirzProjectiveTwist n (hirzBundleTransitionPhase i j b)⁻¹ p) := by
  let s := normalizeHopfRaw 1 ⟨p.rep,p.rep_nonzero⟩
  let e := hirzLevelSpheresHomeomorph n
  let u := e.symm (s,hirzBaseSection i b.val)
  have h : e u = (s,hirzBaseSection i b.val) := e.apply_symm_apply _
  let x : hirzRawOpen n j := ⟨u,by
    change hirzBaseLevel n u ∈ hopfAffineDomain 1 j
    change πₕ (e u).2 ∈ hopfAffineDomain 1 j
    rw [h,hirzBaseSection_projects]
    exact b.property⟩
  have hx : hirzBundleOverlapLift n i j b p = hirzOpenClass n j x := rfl
  rw [hx]
  change hirzBundleForward n j (hirzOpenClass n j x) = _
  rw [hirzBundleForward_class]
  apply Prod.ext
  · apply Subtype.ext
    change πₕ (e u).2 = b.val.val
    rw [h,hirzBaseSection_projects]
  · have hc : hirzRawPhase n j x = hirzBundleTransitionPhase i j b := by
      apply congrArg (hopfPhase 1 j)
      exact Subtype.ext (congrArg Prod.snd h)
    change πₕ (hirzTwist n (hirzRawPhase n j x)⁻¹ (e u).1) =
      hirzProjectiveTwist n (hirzBundleTransitionPhase i j b)⁻¹ p
    rw [hc,h,← hirzProjectiveTwist_proj,sphereFromProj_projects]

theorem hirzBundleTransition_continuous (n : ℕ) (i j : Fin 2) :
    Continuous (fun z : hirzBundleBaseOverlap i j × CP₁ ↦
      hirzBundleTrivialization n j (hirzBundleOverlapLift n i j z.1 z.2)) :=
  (hirzBundleTrivialization n j).continuous.comp (hirzBundleOverlapLift_continuous n i j)

end CannasHarness.Delzant.Ch29Hirzebruch
