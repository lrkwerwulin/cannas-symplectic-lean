import CannasHarness.Chapter17ActualKodairaThurstonComplexAtlas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Independent checks for the four exact printed maps, an actual nontrivial
overlap, and the analytic manifold of their precise orbit quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasRAW.Ch17ActualKodairaThurstonComplex

theorem raw_all_four_printed_complex_coordinates (z : Phase) :
    let w := ktComplexCoordinates z
    ktComplexCoordinates (printedGenerator (0 : Fin 4) z) = (w.1,w.2+1) ∧
    ktComplexCoordinates (printedGenerator (1 : Fin 4) z) = (w.1+Complex.I,w.2) ∧
    ktComplexCoordinates (printedGenerator (2 : Fin 4) z) = (w.1,w.2+Complex.I) ∧
    ktComplexCoordinates (printedGenerator (3 : Fin 4) z) =
      (w.1+1,w.2-Complex.I*w.1-Complex.I/2) :=
  ⟨ktComplex_printedGenerator_one z,ktComplex_printedGenerator_two z,
    ktComplex_printedGenerator_three z,ktComplex_printedGenerator_four z⟩

def rawOrigin : Phase := 0
def rawFourthOrigin : Phase := printedLetter (3 : Fin 4) • rawOrigin
def rawOriginZ : KTComplex := ktComplexCoordinates rawOrigin

/-- Compare two real covering charts whose centers are genuinely related by
the fourth printed generator. The actual overlap has value (1,−i/2) at
the complex origin and sends tangent (i,1) to (i,2), not (i,0). -/
theorem raw_actual_fourth_chart_value_and_complex_derivative :
    let trans := ktComplexTransition rawOrigin rawFourthOrigin
    rawOriginZ ∈ trans.source ∧
      trans rawOriginZ = (1,-Complex.I/2) ∧
      fderiv ℂ trans rawOriginZ (Complex.I,1) = (Complex.I,2) := by
  dsimp
  have h0 : rawOriginZ = (0 : KTComplex) := by
    apply Prod.ext <;> apply Complex.ext <;> norm_num [rawOriginZ,rawOrigin,ktComplexCoordinates]
  have hback : ktRealCoordinates rawOriginZ = rawOrigin := ktComplexCoordinates_leftInverse rawOrigin
  have hπ : ktProjection rawFourthOrigin = ktProjection rawOrigin :=
    ktProjection_smul (printedLetter (3 : Fin 4)) rawOrigin
  have hx : rawOriginZ ∈ (ktComplexChart rawOrigin).target := by
    change ktRealCoordinates rawOriginZ ∈ ktLocalCube rawOrigin
    rw [hback]
    exact ktLocalCube_self rawOrigin
  have hy : ktProjection rawOrigin ∈ (ktComplexChart rawFourthOrigin).source :=
    ⟨rawFourthOrigin,ktLocalCube_self rawFourthOrigin,hπ⟩
  have hs : rawOriginZ ∈ (ktComplexTransition rawOrigin rawFourthOrigin).source := by
    rw [ktComplexTransition,OpenPartialHomeomorph.trans_source]
    refine ⟨hx,?_⟩
    change ktProjection (ktRealCoordinates rawOriginZ) ∈ (ktComplexChart rawFourthOrigin).source
    rwa [hback]
  have hval : ktComplexTransition rawOrigin rawFourthOrigin rawOriginZ =
      ktComplexCoordinates rawFourthOrigin := by
    change ktComplexCoordinates ((ktCubeBranch rawFourthOrigin).symm
      (ktProjection (ktRealCoordinates rawOriginZ))) = _
    have hleft : (ktCubeBranch rawFourthOrigin).symm (ktProjection rawFourthOrigin) = rawFourthOrigin :=
      (ktCubeBranch rawFourthOrigin).left_inv (ktLocalCube_self rawFourthOrigin)
    rw [hback,← hπ,hleft]
  have hval4 : ktComplexCoordinates rawFourthOrigin = (1,-Complex.I/2) := by
    change ktComplexCoordinates (printedGenerator (3 : Fin 4) rawOrigin) = _
    rw [ktComplex_printedGenerator_four]
    change (rawOriginZ.1+1,rawOriginZ.2-Complex.I*rawOriginZ.1-Complex.I/2) = _
    rw [h0]
    norm_num
    ring
  obtain ⟨γ,U,hU,hwU,_,he⟩ :=
    ktComplexTransition_locally_actualDeck rawOrigin rawFourthOrigin rawOriginZ hs
  have hg0 : γ • rawOrigin = rawFourthOrigin := by
    apply ktComplexHomeomorph.injective
    change ktComplexCoordinates (γ • rawOrigin) = ktComplexCoordinates rawFourthOrigin
    rw [actual_gamma_smul_readout,ktComplexCoordinates_affineDeck]
    exact (he hwU).symm.trans hval
  have hg : γ = printedLetter (3 : Fin 4) :=
    IsCancelSMul.right_cancel γ (printedLetter (3 : Fin 4)) rawOrigin hg0
  have hc : printedGammaCoordinates.symm (printedLetter (3 : Fin 4)) = ⟨0,0,0,1⟩ :=
    printedGammaCoordinates.injective ((printedGammaCoordinates.apply_symm_apply _).trans (Subtype.ext rfl))
  have hEv : ∀ᶠ t in 𝓝 rawOriginZ, t ∈ U := hU.mem_nhds hwU
  have hD : HasFDerivAt (ktComplexTransition rawOrigin rawFourthOrigin)
      (ktComplexDeckLinear (printedGammaCoordinates.symm γ)) rawOriginZ :=
    (ktComplexDeck_hasFDerivAt _ _).congr_of_eventuallyEq (hEv.mono fun _ hm => he hm)
  rw [hg,hc] at hD
  refine ⟨hs,hval.trans hval4,?_⟩
  rw [hD.fderiv,ktComplexDeckLinear_apply]
  apply Prod.ext
  · rfl
  · change (1 : ℂ) - ((1 : ℤ) : ℂ)*Complex.I*Complex.I = 2
    norm_num [Complex.I_mul_I]

theorem raw_actual_analytic_complex_quotient :
    IsManifold (𝓘(ℂ, ℂ × ℂ)) ω (Quotient (MulAction.orbitRel PrintedGamma Phase)) :=
  ktActualComplexManifold

#print axioms raw_all_four_printed_complex_coordinates
#print axioms raw_actual_fourth_chart_value_and_complex_derivative
#print axioms raw_actual_analytic_complex_quotient

end CannasRAW.Ch17ActualKodairaThurstonComplex
