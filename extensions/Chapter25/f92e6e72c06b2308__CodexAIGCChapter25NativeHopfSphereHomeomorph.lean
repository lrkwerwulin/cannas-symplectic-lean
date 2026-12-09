import CannasHarness.CodexAIGCChapter25NativeHopfSphereCoordinates

/-! The literal quadratic map has the whole actual real sphere
as its image. A compact-quotient argument yields a homeomorphism. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff InnerProductSpace BigOperators ComplexConjugate
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth

local notation "S₃" => ReebUnitSphere 1
local notation "CP₁" => HopfProjective 1

/-- A genuine point of the earlier S³, from a unit complex pair. -/
def hopfUnitPairPoint (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) : S₃ := by
  let p := realifyHopfCoords 1 ![a,b]
  have he : ‖p‖^2 = ∑ i : Fin 2, Complex.normSq (complexCoordinates 1 p i) := by
    rw [← real_inner_self_eq_norm_sq,inner_coords]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have h' : complexCoordinates 1 p = ![a,b] := complexCoordinates_realify 1 _
  rw [h',Fin.sum_univ_two] at he
  change ‖p‖^2 = Complex.normSq a + Complex.normSq b at he
  rw [h] at he
  exact ⟨p,mem_sphere_zero_iff_norm.2 (by nlinarith only [he,norm_nonneg p])⟩

theorem hopfUnitPairPoint_0 (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    hopfCoord0 (hopfUnitPairPoint a b h) = a := by
  change complexCoordinates 1 (realifyHopfCoords 1 ![a,b]) 0 = a
  rw [complexCoordinates_realify]
  rfl

theorem hopfUnitPairPoint_1 (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    hopfCoord1 (hopfUnitPairPoint a b h) = b := by
  change complexCoordinates 1 (realifyHopfCoords 1 ![a,b]) 1 = b
  rw [complexCoordinates_realify]
  rfl

/-- Surjectivity is explicit, using a positive real first
coordinate off the south pole and the true second-axis point at it. -/
theorem hopfSphereQuadratic_surjective : Function.Surjective hopfSphereQuadratic := by
  intro u
  let x := u.val 0
  let y := u.val 1
  let z := u.val 2
  have hu : x^2 + y^2 + z^2 = 1 := hopfSphereCoordinates_sq u
  have hz : -1 ≤ z := (hopfSphere_height_bounds u).1
  by_cases hs : z = -1
  · have row : x^2 + y^2 = 0 := by nlinarith only [hu,hs]
    have hx : x = 0 := by nlinarith only [row,sq_nonneg y]
    have hy : y = 0 := by nlinarith only [row,sq_nonneg x]
    let hm : Complex.normSq (0:ℂ) + Complex.normSq (1:ℂ) = 1 := by simp
    let p := hopfUnitPairPoint 0 1 hm
    have h₀ : hopfCoord0 p = 0 := hopfUnitPairPoint_0 0 1 hm
    have h₁ : hopfCoord1 p = 1 := hopfUnitPairPoint_1 0 1 hm
    have hC : hopfOffDiagonal p = 0 := by simp [hopfOffDiagonal,h₀]
    have hZ : hopfHeight p = -1 := by simp [hopfHeight,h₀,h₁]
    refine ⟨p,Subtype.ext ?_⟩
    ext i
    fin_cases i
    · change (hopfSphereQuadratic p).val 0 = x
      rw [hopfSphereQuadratic_x,hC,hx,Complex.zero_re,mul_zero]
    · change (hopfSphereQuadratic p).val 1 = y
      rw [hopfSphereQuadratic_y,hC,hy,Complex.zero_im,mul_zero]
    · change (hopfSphereQuadratic p).val 2 = z
      rw [hopfSphereQuadratic_z,hZ,hs]
  · have ha₁ : 0 < (1+z)/2 := by
      have hz' := lt_of_le_of_ne hz (Ne.symm hs)
      linarith only [hz']
    let a := Real.sqrt ((1+z)/2)
    have ha : 0 < a := Real.sqrt_pos.2 ha₁
    have ha₂ : a^2 = (1+z)/2 := Real.sq_sqrt ha₁.le
    let w : ℂ := ⟨x,y⟩
    let b := w / (↑(2*a) : ℂ)
    have hwa : Complex.normSq w = x^2+y^2 := by
      rw [Complex.normSq_apply]
      change x*x+y*y = x^2+y^2
      ring
    have hb : Complex.normSq b = (1-z)/2 := by
      unfold b
      rw [Complex.normSq_div,Complex.normSq_ofReal,hwa]
      have hd : (2*a)*(2*a) ≠ 0 := by positivity
      apply (div_eq_iff hd).mpr
      nlinarith only [ha₂,hu]
    have hA : Complex.normSq (a : ℂ) = (1+z)/2 := by
      rw [Complex.normSq_ofReal,← sq,ha₂]
    have hm : Complex.normSq (a : ℂ) + Complex.normSq b = 1 := by linarith only [hA,hb]
    let p := hopfUnitPairPoint (a : ℂ) b hm
    have h₀ : hopfCoord0 p = (a : ℂ) := hopfUnitPairPoint_0 _ _ hm
    have h₁ : hopfCoord1 p = b := hopfUnitPairPoint_1 _ _ hm
    have hC : 2 * hopfOffDiagonal p = w := by
      rw [hopfOffDiagonal,h₀,h₁,Complex.conj_ofReal]
      change 2 * ((a : ℂ) * (w / (↑(2*a) : ℂ))) = w
      rw [← mul_assoc,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_div_cancel₀]
      exact mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr ha.ne')
    have hZ : hopfHeight p = z := by
      rw [hopfHeight,h₀,h₁,hA,hb]
      ring
    refine ⟨p,Subtype.ext ?_⟩
    ext i
    fin_cases i
    · change (hopfSphereQuadratic p).val 0 = x
      rw [hopfSphereQuadratic_x]
      exact (by simpa [w,Complex.mul_re] using congrArg Complex.re hC)
    · change (hopfSphereQuadratic p).val 1 = y
      rw [hopfSphereQuadratic_y]
      exact (by simpa [w,Complex.mul_im] using congrArg Complex.im hC)
    · exact (hopfSphereQuadratic_z p).trans hZ

theorem projectiveToHopfSphere_surjective : Function.Surjective projectiveToHopfSphere := by
  intro u
  obtain ⟨p,hp⟩ := hopfSphereQuadratic_surjective u
  exact ⟨hopfProjectivization 1 p,(projectiveToHopfSphere_proj p).trans hp⟩

theorem hopfProjectiveOne_compact : CompactSpace CP₁ := by
  refine ⟨?_⟩
  rw [← range_eq_univ.2 (hopfProjection_isQuotientMap 1).surjective]
  exact isCompact_range (hopfProjection_continuous 1)

/-- The literal CP¹ is homeomorphic to the literal real S², via
the actual descended quadratic map. -/
def projectiveOneSphereHomeomorph : CP₁ ≃ₜ HopfS2 := by
  letI := hopfProjectiveOne_compact
  exact (Equiv.ofBijective projectiveToHopfSphere
    ⟨projectiveToHopfSphere_injective,projectiveToHopfSphere_surjective⟩).toHomeomorphOfContinuousClosed
      projectiveToHopfSphere_continuous projectiveToHopfSphere_continuous.isClosedMap

theorem projectiveOneSphereHomeomorph_apply (q : CP₁) :
    projectiveOneSphereHomeomorph q = projectiveToHopfSphere q := rfl

theorem projectiveOneSphereHomeomorph_proj (p : S₃) :
    projectiveOneSphereHomeomorph (hopfProjectivization 1 p) = hopfSphereQuadratic p :=
  projectiveToHopfSphere_proj p

end CannasHarness.Smooth.Ch25Hopf
