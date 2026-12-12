import CannasHarness.Chapter28OrbitMoserInvariantPencil

/-! The genuine ORIGINAL-sign native inverse Moser field on the actual
orbit model, smooth on a TRUE OPEN spacetime domain, fixes the whole
zero orbit for all real times, and is equivariant wherever the pencil
is nondegenerate. No flow, invariant cutoff or normal form is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OrbitEquivariantMoserField
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16BanyagaPencil
open CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
open CannasHarness.Smooth.Ch07NativePencilOpen
open CannasHarness.Smooth.Ch07RelativeInverseContraction
open CannasHarness.Smooth.Ch07RelativeMoserFieldSmooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Chapter28ActualRelativeCandidateInvariance
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28OrbitMoserInvariantPencil
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (P : ActualRadialOrbitTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => TubeQuotient P.tube
local instance actualQuotientCharts : ChartedSpace E Q := tubeChartedSpace P.tube
local instance actualQuotientManifold : IsManifold IE ∞ Q := tube_isManifold P.tube

include hPres in
/-- The shared actual native inverse contraction, with no inverse-field
witness or altered sign introduced by the orbit specialization. -/
def orbitMoserField (t : ℝ) (q : Q) : TangentSpace IE q :=
  moserField (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P)
    (orbitRelativePrimitive eta hPres S C P) t q

include hPres in
/-- The actual nondegenerate OPEN domain of this native field. -/
def orbitMoserDomain : Set (ℝ×Q) :=
  fieldDomain (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) univ

include hPres in
theorem orbitMoserDomain_open : IsOpen (orbitMoserDomain eta hPres S C P) :=
  fieldDomain_open _ _ univ isOpen_univ

include hPres in
/-- Joint native smoothness into the ACTUAL tangent bundle, not a raw
product tangent topology or a closed-time extension hypothesis. -/
theorem orbitMoserField_section_smoothOn :
    ContMDiffOn ((IR).prod IE) (IE).tangent ∞
      (fun z : ℝ×Q ↦ (⟨z.2,orbitMoserField eta hPres S C P z.1 z.2⟩ : TangentBundle IE Q))
      (orbitMoserDomain eta hPres S C P) :=
  moserField_section_smoothOn _ _ _ univ isOpen_univ (orbitRelativePrimitive_smoothOn eta hPres S C P)

include hPres in
/-- Whole ambient relative vanishing yields field zero on EVERY point
of the nonfixed zero orbit, for EVERY real clock value. -/
theorem orbitMoserField_whole_zero (q : Q) (hq : q ∈ zeroOrbit P.tube) (t : ℝ) :
    orbitMoserField eta hPres S C P t q = 0 := by
  change ((show E [⋀^Fin 2]→L[ℝ]ℝ from
    (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q).curryLeft).inverse
      (-orbitRelativePrimitive eta hPres S C P q) = 0
  rw [orbitRelativePrimitive_whole_zero eta hPres S C P q hq,neg_zero,map_zero]

include hPres in
/-- Literal equation i_X omega_t=-alpha with d alpha=Gamma-model. -/
theorem orbitMoserField_contraction (t : ℝ) (q : Q)
    (hnd : pointNondegenerate (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q)
    (v : E) :
    Form.eval₂ (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q
      (orbitMoserField eta hPres S C P t q) v =
        -Form.eval₁ (orbitRelativePrimitive eta hPres S C P) q v := contraction_eval _ _ _ t q hnd v

include hPres in
/-- GENUINE native covariance follows from actual invariant forms and
primitive and uniqueness of inverse contraction at the target point.
No equivariant field, flow, invariant cutoff or representation is supplied. -/
theorem orbitMoserField_equivariant (a : G) (t : ℝ) (q : Q)
    (hnd : pointNondegenerate (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q)
    (hndA : pointNondegenerate (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t)
      (quotientAction P.tube a q)) :
    nativeActionDifferential P.tube a q (orbitMoserField eta hPres S C P t q) =
      orbitMoserField eta hPres S C P t (quotientAction P.tube a q) := by
  let w0 := orbitModelForm eta hPres S C P
  let w1 := orbitOriginalForm eta S C P
  let alpha := orbitRelativePrimitive eta hPres S C P
  let A := nativeActionDifferential P.tube a q
  let x := orbitMoserField eta hPres S C P t q
  have hi := contraction_invertible w0 (quotientAction P.tube a q)
    ((pencil w0 w1 t) (quotientAction P.tube a q)) hndA
  symm
  apply hi.inverse_apply_eq.mpr
  symm
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv : vs = ![vs 0] := by funext i; fin_cases i; rfl
  rw [hv]
  change (pencil w0 w1 t) (quotientAction P.tube a q) ![A x,vs 0] = -alpha (quotientAction P.tube a q) ![vs 0]
  have hInv := orbitPencil_invariant eta hPres S C P t a q x (A.symm (vs 0))
  have hAlpha := congrArg (fun B : E [⋀^Fin 1]→L[ℝ]ℝ ↦ B ![A.symm (vs 0)])
    (orbitRelativePrimitive_invariant eta hPres S C P a q)
  rw [oneFormPullback_eval] at hAlpha
  have hCancel : A (A.symm (vs 0)) = vs 0 := A.apply_symm_apply _
  change (pencil w0 w1 t) (quotientAction P.tube a q) ![A x,A (A.symm (vs 0))] =
    (pencil w0 w1 t) q ![x,A.symm (vs 0)] at hInv
  change alpha (quotientAction P.tube a q) ![A (A.symm (vs 0))] = alpha q ![A.symm (vs 0)] at hAlpha
  rw [hCancel] at hInv hAlpha
  exact hInv.trans ((orbitMoserField_contraction eta hPres S C P t q hnd (A.symm (vs 0))).trans
    (congrArg Neg.neg hAlpha.symm))

end CannasHarness.Chapter28OrbitEquivariantMoserField
