import CannasHarness.CodexAIGCChapter25NativeHopfSmoothBase

/-! The exact projectivization of the earlier S³ maps to the literal
unit S² by the Hopf quadratic map, with the original quotient topology. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff InnerProductSpace BigOperators ComplexConjugate
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

attribute [local instance] hopfProjectiveTopology hopfComplexMul
attribute [local instance] hopfProjectiveCharted hopfProjectiveSmooth

abbrev HopfS2Ambient := EuclideanSpace ℝ (Fin 3)
abbrev HopfS2 := sphere (0 : HopfS2Ambient) 1

local notation "S₃" => ReebUnitSphere 1
local notation "CP₁" => HopfProjective 1
local notation "I₂" => 𝓡 2
local notation "I₃" => 𝓡 3
local notation "Iₐ" => 𝓘(ℝ,HopfS2Ambient)
local notation "I𝕔" => 𝓘(ℝ,ℂ)

local instance dimHopfMapS2 : Fact (Module.finrank ℝ HopfS2Ambient = 2+1) := ⟨by simp⟩
local instance dimHopfMapS3 : Fact (Module.finrank ℝ (ReebSphereAmbient 1) = 3+1) := ⟨by simp⟩

abbrev hopfCoord0 (p : S₃) : ℂ := complexCoordinates 1 p.val (0 : Fin 2)
abbrev hopfCoord1 (p : S₃) : ℂ := complexCoordinates 1 p.val (1 : Fin 2)

theorem hopfUnitNormSq (p : S₃) :
    Complex.normSq (hopfCoord0 p) + Complex.normSq (hopfCoord1 p) = 1 := by
  have he : ‖p.val‖^2 = ∑ i : Fin 2, Complex.normSq (complexCoordinates 1 p.val i) := by
    rw [← real_inner_self_eq_norm_sq,inner_coords]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [mem_sphere_zero_iff_norm.mp p.property,one_pow,Fin.sum_univ_two] at he
  exact he.symm

/-- The true off-diagonal complex coordinate of the Hopf quadratic
map with north pole on the first coordinate axis. -/
def hopfOffDiagonal (p : S₃) : ℂ := conj (hopfCoord0 p) * hopfCoord1 p

def hopfHeight (p : S₃) : ℝ :=
  Complex.normSq (hopfCoord0 p) - Complex.normSq (hopfCoord1 p)

def hopfSphereAmbient (p : S₃) : HopfS2Ambient :=
  WithLp.toLp 2 ![2 * (hopfOffDiagonal p).re,2 * (hopfOffDiagonal p).im,hopfHeight p]

theorem hopfSphereAmbient_mem (p : S₃) :
    hopfSphereAmbient p ∈ sphere (0 : HopfS2Ambient) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h : ‖hopfSphereAmbient p‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    let w := hopfOffDiagonal p
    let u := Complex.normSq (hopfCoord0 p)
    let v := Complex.normSq (hopfCoord1 p)
    change ‖2*w.re‖^2 + ‖2*w.im‖^2 + ‖u-v‖^2 = 1
    simp only [Real.norm_eq_abs,sq_abs]
    calc
      _ = 4 * Complex.normSq w + (u-v)^2 := by rw [Complex.normSq_apply]; ring
      _ = (u+v)^2 := by
        have hW : Complex.normSq w = u*v := by
          dsimp only [w,hopfOffDiagonal,u,v]
          rw [Complex.normSq_mul,Complex.normSq_conj]
        rw [hW]
        ring
      _ = 1 := by
        have hs : u+v = 1 := hopfUnitNormSq p
        rw [hs,one_pow]
  nlinarith only [h,norm_nonneg (hopfSphereAmbient p)]

/-- Actual quadratic Hopf map from S³ to a separately modeled
Euclidean unit sphere S². -/
def hopfSphereQuadratic (p : S₃) : HopfS2 :=
  ⟨hopfSphereAmbient p,hopfSphereAmbient_mem p⟩

theorem hopfSphereQuadratic_x (p : S₃) :
    (hopfSphereQuadratic p).val 0 = 2 * (hopfOffDiagonal p).re := rfl

theorem hopfSphereQuadratic_y (p : S₃) :
    (hopfSphereQuadratic p).val 1 = 2 * (hopfOffDiagonal p).im := rfl

theorem hopfSphereQuadratic_z (p : S₃) :
    (hopfSphereQuadratic p).val 2 = hopfHeight p := rfl

theorem hopfNormSq_scale (g : Circle) (p : S₃) (i : Fin 2) :
    Complex.normSq (complexCoordinates 1 (hopfCircleScale 1 g p).val i) =
      Complex.normSq (complexCoordinates 1 p.val i) := by
  have h : complexCoordinates 1 (hopfCircleScale 1 g p).val i =
      (g : ℂ) * complexCoordinates 1 p.val i := congrFun (hopfCircleScale_coords 1 g p) i
  rw [h,Complex.normSq_mul,g.normSq_coe,one_mul]

theorem hopfOffDiagonal_scale (g : Circle) (p : S₃) :
    hopfOffDiagonal (hopfCircleScale 1 g p) = hopfOffDiagonal p := by
  unfold hopfOffDiagonal
  change conj (complexCoordinates 1 (hopfCircleScale 1 g p).val 0) *
    complexCoordinates 1 (hopfCircleScale 1 g p).val 1 = _
  rw [show complexCoordinates 1 (hopfCircleScale 1 g p).val 0 = (g : ℂ) * hopfCoord0 p
    from congrFun (hopfCircleScale_coords 1 g p) 0,
    show complexCoordinates 1 (hopfCircleScale 1 g p).val 1 = (g : ℂ) * hopfCoord1 p
    from congrFun (hopfCircleScale_coords 1 g p) 1]
  have hg : conj (g : ℂ) * (g : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,g.normSq_coe,Complex.ofReal_one]
  rw [map_mul]
  calc
    _ = (conj (g : ℂ) * (g : ℂ)) * (conj (hopfCoord0 p) * hopfCoord1 p) := by ring
    _ = _ := by rw [hg,one_mul]

theorem hopfSphereQuadratic_scale (g : Circle) (p : S₃) :
    hopfSphereQuadratic (hopfCircleScale 1 g p) = hopfSphereQuadratic p := by
  apply Subtype.ext
  have hC := hopfOffDiagonal_scale g p
  have hH : hopfHeight (hopfCircleScale 1 g p) = hopfHeight p := by
    unfold hopfHeight
    exact congrArg₂ (· - ·) (hopfNormSq_scale g p 0) (hopfNormSq_scale g p 1)
  change (WithLp.toLp 2 ![2*(hopfOffDiagonal (hopfCircleScale 1 g p)).re,
      2*(hopfOffDiagonal (hopfCircleScale 1 g p)).im,hopfHeight (hopfCircleScale 1 g p)] :
      HopfS2Ambient) = WithLp.toLp 2 ![2*(hopfOffDiagonal p).re,
      2*(hopfOffDiagonal p).im,hopfHeight p]
  rw [hC,hH]

theorem hopfSphereQuadratic_contMDiff : ContMDiff I₃ I₂ ∞ hopfSphereQuadratic := by
  have h₀ := hopfPivot_contMDiff 1 (0 : Fin 2)
  have h₁ := hopfPivot_contMDiff 1 (1 : Fin 2)
  have hC : ContMDiff I₃ I𝕔 ∞ hopfOffDiagonal :=
    (Complex.conjCLE.contDiff.contMDiff.comp h₀).mul h₁
  have hN : ContDiff ℝ ∞ Complex.normSq := by
    change ContDiff ℝ ∞ (fun x : ℂ ↦ x.re*x.re + x.im*x.im)
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hH : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ hopfHeight :=
    (hN.contMDiff.comp h₀).sub (hN.contMDiff.comp h₁)
  have hv : ContMDiff I₃ 𝓘(ℝ,Fin 3 → ℝ) ∞
      (fun p : S₃ ↦ ![2*(hopfOffDiagonal p).re,2*(hopfOffDiagonal p).im,hopfHeight p]) := by
    apply contMDiff_pi_space.2
    intro i
    fin_cases i
    · let l : ℝ →L[ℝ] ℝ := (2:ℝ) • ContinuousLinearMap.id ℝ ℝ
      exact l.contDiff.contMDiff.comp (Complex.reCLM.contDiff.contMDiff.comp hC)
    · let l : ℝ →L[ℝ] ℝ := (2:ℝ) • ContinuousLinearMap.id ℝ ℝ
      exact l.contDiff.contMDiff.comp (Complex.imCLM.contDiff.contMDiff.comp hC)
    · exact hH
  have hA : ContMDiff I₃ Iₐ ∞ hopfSphereAmbient :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.contMDiff.comp hv
  exact hA.codRestrict_sphere hopfSphereAmbient_mem

/-- Descend the actual quadratic map to the exact CP¹ of the
principal-bundle chart, with no assumed identification with S². -/
def projectiveToHopfSphere (q : CP₁) : HopfS2 :=
  hopfSphereQuadratic (normalizeHopfRaw 1 ⟨q.rep,q.rep_nonzero⟩)

theorem projectiveToHopfSphere_proj (p : S₃) :
    projectiveToHopfSphere (hopfProjectivization 1 p) = hopfSphereQuadratic p := by
  let q := hopfProjectivization 1 p
  let w := normalizeHopfRaw 1 (⟨q.rep,q.rep_nonzero⟩ : HopfRaw 1)
  have hq : hopfProjectivization 1 w = q :=
    (normalizeHopfRaw_projects 1 _).trans q.mk_rep
  obtain ⟨g,hg⟩ := (hopfProjection_eq_iff_circleOrbit 1 w p).1 hq
  change hopfSphereQuadratic w = hopfSphereQuadratic p
  rw [← hg,hopfSphereQuadratic_scale]

theorem projectiveToHopfSphere_continuous : Continuous projectiveToHopfSphere := by
  apply (hopfProjection_isQuotientMap 1).continuous_iff.2
  have he : projectiveToHopfSphere ∘ hopfProjectivization 1 = hopfSphereQuadratic :=
    funext projectiveToHopfSphere_proj
  rw [he]
  exact hopfSphereQuadratic_contMDiff.continuous

end CannasHarness.Smooth.Ch25Hopf
