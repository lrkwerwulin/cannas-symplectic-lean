import CannasHarness.Chapter29IntervalResidualHamiltonian

/-!
# The ACTUAL residual circle action preserves the ACTUAL reduced form

This is a direct proof in both genuine quotient charts, using the actual
coordinate multiplication characters, actual native chain rules, and
the already constructed global quotient form. Form preservation is not
supplied as a hypothesis, and no flow-preservation theorem is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalResidualSymplectic
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalSymplecticTransition
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian

theorem chartCharacter_norm (i : Fin 2) (u : Circle) : ‖chartCharacter i u‖ = 1 := by
  fin_cases i <;> simp [chartCharacter]

theorem localForm_character (a b : ℝ) (i : Fin 2) (u : Circle) (w h k : ℂ) :
    localForm a b (chartCharacter i u*w) (chartCharacter i u*(h : ℂ)) (chartCharacter i u*(k : ℂ)) =
      localForm a b w h k := by
  have hd : denominator (chartCharacter i u*w) = denominator w := by
    simp [denominator_eq,chartCharacter_norm]
  unfold localForm
  rw [planeArea_mul]
  simp [localCoefficient,hd,chartCharacter_norm]

section Native
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

theorem residualAction_fixed_contMDiff (u : Circle) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (residualAction u : OrbitQuotient a b → OrbitQuotient a b) :=
  (residualSmoothAction (a := a) (b := b)).smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem residualAction_chart_mfderiv (i : Fin 2) (u : Circle) (w : ℂ) :
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (residualAction u) ((orbitChart hab i).symm w)).comp
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm w) =
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm (chartCharacter i u*w)).comp
      (chartCharacter i u • (ContinuousLinearMap.id ℝ ℂ)) := by
  have he : (orbitChart hab i).MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) :=
    mdifferentiable_of_mem_atlas ⟨i,rfl⟩
  let L : ℂ →L[ℝ] ℂ := chartCharacter i u • (ContinuousLinearMap.id ℝ ℂ)
  have hl : HasFDerivAt (fun z : ℂ ↦ chartCharacter i u*z) L w := by
    convert! L.hasFDerivAt using 1
  have hfun : (residualAction u : OrbitQuotient a b → OrbitQuotient a b) ∘ (orbitChart hab i).symm =
      (orbitChart hab i).symm ∘ (fun z : ℂ ↦ chartCharacter i u*z) := by
    funext z
    exact residualAction_chart hab i u z
  have hleft := mfderiv_comp w ((residualAction_fixed_contMDiff u).mdifferentiableAt (by simp))
    (he.mdifferentiableAt_symm (by simp))
  have hright := mfderiv_comp w (he.mdifferentiableAt_symm (by simp)) hl.differentiableAt.mdifferentiableAt
  rw [hfun,hright,mfderiv_eq_fderiv,hl.fderiv] at hleft
  exact hleft.symm

theorem actualForm_chart_value (i : Fin 2) (w h k : ℂ) :
    (actualQuotientSymplecticForm hab).form ((orbitChart hab i).symm w)
      ![mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm w h,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm w k] = localForm a b w h k := by
  have hh := congrArg (fun f : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ f ![h,k])
    (actualQuotientSymplecticForm_pullback_chart hab i w)
  convert! hh using 1

/-- Every element of the ACTUAL original residual circle preserves Ω. -/
theorem residualAction_preserves_value (u : Circle) (q : OrbitQuotient a b)
    (v t : TangentSpace 𝓘(ℝ,ℂ) q) :
    (Form.pullback (E := ℂ) (M := OrbitQuotient a b) (residualAction u)
      (actualQuotientSymplecticForm hab).form q) ![v,t] =
      (actualQuotientSymplecticForm hab).form q ![v,t] := by
  obtain ⟨i,w,rfl⟩ := orbitChart_covers q
  have he : (orbitChart hab i).MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) :=
    mdifferentiable_of_mem_atlas ⟨i,rfl⟩
  obtain ⟨h,rfl⟩ := he.symm.mfderiv_surjective (by simp) v
  obtain ⟨k,rfl⟩ := he.symm.mfderiv_surjective (by simp) t
  let h0 : ℂ := h
  let k0 : ℂ := k
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)
    (residualAction u) ((orbitChart hab i).symm w)
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm w
  let C : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm (chartCharacter i u*w)
  let F : OrbitQuotient a b → ℂ [⋀^Fin 2]→L[ℝ] ℝ := fun p ↦ (actualQuotientSymplecticForm hab).form p
  have hd := residualAction_chart_mfderiv (a := a) (b := b) i u w
  have hdir (z : ℂ) : A (B z) = C (chartCharacter i u*z) := by
    have hh := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L z) hd
    convert! hh using 1
  have hpoint : F (residualAction u ((orbitChart hab i).symm w)) =
      F ((orbitChart hab i).symm (chartCharacter i u*w)) :=
    congrArg F (residualAction_chart hab i u w)
  have hsource : F ((orbitChart hab i).symm w) ![B h0,B k0] = localForm a b w h0 k0 := by
    convert! actualForm_chart_value (a := a) (b := b) i w h0 k0 using 1
  have htarget : F ((orbitChart hab i).symm (chartCharacter i u*w))
      ![C (chartCharacter i u*(h0 : ℂ)),C (chartCharacter i u*(k0 : ℂ))] =
      localForm a b (chartCharacter i u*w) (chartCharacter i u*(h0 : ℂ)) (chartCharacter i u*(k0 : ℂ)) := by
    convert! actualForm_chart_value (a := a) (b := b) i (chartCharacter i u*w)
      (chartCharacter i u*(h0 : ℂ)) (chartCharacter i u*(k0 : ℂ)) using 1
  have hplain : F (residualAction u ((orbitChart hab i).symm w)) ![A (B h0),A (B k0)] =
      F ((orbitChart hab i).symm w) ![B h0,B k0] := by
    rw [hpoint,hdir h0,hdir k0,htarget,localForm_character,hsource]
  unfold Form.pullback
  convert! hplain using 1

theorem residualAction_preserves_form (u : Circle) :
    Form.pullback (E := ℂ) (M := OrbitQuotient a b) (residualAction u)
      (actualQuotientSymplecticForm hab).form = (actualQuotientSymplecticForm hab).form := by
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  exact residualAction_preserves_value u q (v 0) (v 1)

theorem residualAction_isSymplectic :
    (residualSmoothAction (a := a) (b := b)).IsSymplectic (actualQuotientSymplecticForm hab) :=
  residualAction_preserves_form

/-- Actual native Hamiltonian action with the EXACT period-one generator,
not merely its local or supplied differential identity. -/
theorem residualAction_isHamiltonianWithGenerator :
    (residualSmoothAction (a := a) (b := b)).IsHamiltonianWithGenerator
      (actualQuotientSymplecticForm hab) unitPeriodGenerator :=
  ⟨residualAction_isSymplectic,residualMoment a b,residualMoment_contMDiff,
    residualUnitPeriod_moment_identity⟩

end Native

theorem actualResidual_isHamiltonianWithGenerator {a b : ℝ} (hab : a < b) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    letI : Fact (a < b) := ⟨hab⟩
    (residualSmoothAction (a := a) (b := b)).IsHamiltonianWithGenerator
      (actualQuotientSymplecticForm hab) unitPeriodGenerator := by
  letI : Fact (a < b) := ⟨hab⟩
  exact residualAction_isHamiltonianWithGenerator

end CannasHarness.Chapter29IntervalResidualSymplectic
