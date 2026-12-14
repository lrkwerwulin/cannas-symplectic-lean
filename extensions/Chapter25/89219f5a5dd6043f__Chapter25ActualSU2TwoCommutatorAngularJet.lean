import CannasHarness.Chapter25ActualSU2NormalizedCommutatorCurve

/-! At the explicit diagonal genus-three tuple vary the last two pairs
along actual special unitary curves. The second diagonal coefficient
of the true relator is precisely the signed particle angular term. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
open ComplexConjugate Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch25SU2

def genusThreeCommutatorVariation (z : Circle) (u₁ v₁ u₂ v₂ : ℂ) (t : ℝ) :
    SurfacePresentationTuple3 :=
  ![(stockCircleTorus z,1),
    (rationalSU2Path u₁ t,rationalSU2Path v₁ t),
    (rationalSU2Path u₂ t,rationalSU2Path v₂ t)]

theorem genusThreeCommutatorVariation_zero (z : Circle) (u₁ v₁ u₂ v₂ : ℂ) :
    genusThreeCommutatorVariation z u₁ v₁ u₂ v₂ 0 = (diagonalGenusThreeTuple z).val := by
  funext i
  fin_cases i <;>
    simp [genusThreeCommutatorVariation,diagonalGenusThreeTuple,rationalSU2Path_zero]

def twoCommutatorDiagJet (u₁ v₁ u₂ v₂ : ℂ) (t : ℝ) : ℂ :=
  commutatorSecondCurve t u₁ v₁ + commutatorSecondCurve t u₂ v₂ +
    (t : ℂ)^2*commutatorSecondCurve t u₁ v₁*commutatorSecondCurve t u₂ v₂ -
    (t : ℂ)^4*commutatorThirdCurve t u₁ v₁*conj (commutatorThirdCurve t u₂ v₂)

private def twoCommutatorOffEntry (u₁ v₁ u₂ v₂ : ℂ) (t : ℝ) : ℂ :=
  (1+(t : ℂ)^2*commutatorSecondCurve t u₁ v₁)*((t : ℂ)^3*commutatorThirdCurve t u₂ v₂) +
    ((t : ℂ)^3*commutatorThirdCurve t u₁ v₁)*conj (1+(t : ℂ)^2*commutatorSecondCurve t u₂ v₂)

private theorem genusThreeCommutatorVariation_frame (z : Circle) (u₁ v₁ u₂ v₂ : ℂ) (t : ℝ) :
    (genusThreeCommRelator (genusThreeCommutatorVariation z u₁ v₁ u₂ v₂ t)).val =
      su2Frame (1+(t : ℂ)^2*twoCommutatorDiagJet u₁ v₁ u₂ v₂ t)
        (twoCommutatorOffEntry u₁ v₁ u₂ v₂ t) := by
  have h : su2PairCommutator (stockCircleTorus z,1) = 1 := by
    simp [su2PairCommutator]
  change (su2PairCommutator (stockCircleTorus z,1) *
    su2PairCommutator (rationalSU2Path u₁ t,rationalSU2Path v₁ t) *
    su2PairCommutator (rationalSU2Path u₂ t,rationalSU2Path v₂ t)).val = _
  rw [h,one_mul]
  change (su2PairCommutator (rationalSU2Path u₁ t,rationalSU2Path v₁ t)).val *
    (su2PairCommutator (rationalSU2Path u₂ t,rationalSU2Path v₂ t)).val = _
  rw [normalized_su2_commutator_exact,normalized_su2_commutator_exact,su2Frame_mul]
  refine congrArg₂ su2Frame ?_ rfl
  simp only [twoCommutatorDiagJet,map_mul,map_pow,Complex.conj_ofReal]
  ring

theorem genusThreeCommutatorVariation_diagonal_exact
    (z : Circle) (u₁ v₁ u₂ v₂ : ℂ) (t : ℝ) :
    let M := (genusThreeCommRelator (genusThreeCommutatorVariation z u₁ v₁ u₂ v₂ t)).val
    M 0 0 = 1+(t : ℂ)^2*twoCommutatorDiagJet u₁ v₁ u₂ v₂ t ∧
    M 1 1 = 1+(t : ℂ)^2*conj (twoCommutatorDiagJet u₁ v₁ u₂ v₂ t) := by
  dsimp only
  rw [genusThreeCommutatorVariation_frame]
  refine ⟨rfl,?_⟩
  change conj (1+(t : ℂ)^2*twoCommutatorDiagJet u₁ v₁ u₂ v₂ t) = _
  simp

def literalPairAngular (u v : ℂ) : ℝ := u.re*v.im-u.im*v.re

def literalTwoParticleAngular (u₁ v₁ u₂ v₂ : ℂ) : ℝ :=
  literalPairAngular u₁ v₁ + literalPairAngular u₂ v₂

theorem commutatorBeta_signed_pair (u v : ℂ) :
    commutatorBeta u v = ((2*literalPairAngular u v : ℝ) : ℂ)*Complex.I := by
  apply Complex.ext <;>
    simp only [commutatorBeta,literalPairAngular,Complex.mul_re,Complex.mul_im,Complex.sub_re,
      Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im] <;> ring

theorem twoCommutatorDiagJet_zero (u₁ v₁ u₂ v₂ : ℂ) :
    twoCommutatorDiagJet u₁ v₁ u₂ v₂ 0 =
      ((2*literalTwoParticleAngular u₁ v₁ u₂ v₂ : ℝ) : ℂ)*Complex.I := by
  simp [twoCommutatorDiagJet,commutatorSecondCurve,commutatorScalar,su2CommNormalizer_zero]
  have hr : 2*literalPairAngular u₁ v₁ + 2*literalPairAngular u₂ v₂ =
      2*(literalPairAngular u₁ v₁ + literalPairAngular u₂ v₂) := by ring
  rw [commutatorBeta_signed_pair,commutatorBeta_signed_pair,← add_mul,
    ← Complex.ofReal_add,hr,literalTwoParticleAngular]
  norm_num [Complex.ofReal_mul]

private theorem continuous_commutatorScalar (u v : ℂ) :
    Continuous (fun t : ℝ => commutatorScalar t u v) :=
  ((Complex.continuous_ofReal.comp (su2CommNormalizer_continuous u)).pow 2).mul
    ((Complex.continuous_ofReal.comp (su2CommNormalizer_continuous v)).pow 2)

private theorem continuous_commutatorSecondCurve (u v : ℂ) :
    Continuous (fun t : ℝ => commutatorSecondCurve t u v) :=
  (continuous_commutatorScalar u v).mul
    (continuous_const.add ((Complex.continuous_ofReal.pow 2).mul continuous_const))

private theorem continuous_commutatorThirdCurve (u v : ℂ) :
    Continuous (fun t : ℝ => commutatorThirdCurve t u v) :=
  (continuous_commutatorScalar u v).mul continuous_const

theorem twoCommutatorDiagJet_continuous (u₁ v₁ u₂ v₂ : ℂ) :
    Continuous (twoCommutatorDiagJet u₁ v₁ u₂ v₂) := by
  have hc₁ := continuous_commutatorSecondCurve u₁ v₁
  have hc₂ := continuous_commutatorSecondCurve u₂ v₂
  have hd₁ := continuous_commutatorThirdCurve u₁ v₁
  have hd₂ := continuous_commutatorThirdCurve u₂ v₂
  exact ((hc₁.add hc₂).add (((Complex.continuous_ofReal.pow 2).mul hc₁).mul hc₂)).sub
    (((Complex.continuous_ofReal.pow 4).mul hd₁).mul (Complex.continuous_conj.comp hd₂))

theorem genuine_genusThree_commutator_second_diagonal_limit
    (z : Circle) (u₁ v₁ u₂ v₂ : ℂ) :
    Tendsto (fun t : ℝ =>
      ((genusThreeCommRelator (genusThreeCommutatorVariation z u₁ v₁ u₂ v₂ t)).val 0 0-1) /
        (t : ℂ)^2) (𝓝[≠] (0 : ℝ))
      (𝓝 (((2*literalTwoParticleAngular u₁ v₁ u₂ v₂ : ℝ) : ℂ)*Complex.I)) := by
  have heq :
      (fun t : ℝ => ((genusThreeCommRelator
        (genusThreeCommutatorVariation z u₁ v₁ u₂ v₂ t)).val 0 0-1)/(t : ℂ)^2) =ᶠ[𝓝[≠] (0 : ℝ)]
      twoCommutatorDiagJet u₁ v₁ u₂ v₂ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [(genusThreeCommutatorVariation_diagonal_exact z u₁ v₁ u₂ v₂ t).1,
      add_sub_cancel_left,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]
  have hv : Tendsto (twoCommutatorDiagJet u₁ v₁ u₂ v₂) (𝓝[≠] (0 : ℝ))
      (𝓝 (twoCommutatorDiagJet u₁ v₁ u₂ v₂ 0)) :=
    ((twoCommutatorDiagJet_continuous u₁ v₁ u₂ v₂).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  rw [twoCommutatorDiagJet_zero] at hv
  exact hv.congr' heq.symm

#print axioms genusThreeCommutatorVariation_zero
#print axioms genusThreeCommutatorVariation_diagonal_exact
#print axioms commutatorBeta_signed_pair
#print axioms twoCommutatorDiagJet_zero
#print axioms twoCommutatorDiagJet_continuous
#print axioms genuine_genusThree_commutator_second_diagonal_limit
end CannasHarness.Smooth.Ch25SU2
