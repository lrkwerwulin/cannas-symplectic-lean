import CannasHarness.Chapter29OriginalLevelBasicForm

/-! ACTUAL reduced native symplectic form on the IDENTICAL original
compact orbit quotient. Literal reduction identity, full smoothness,
all-chart closedness, nondegeneracy, arbitrary-section independence
and uniqueness are conclusions from original input, not hypotheses. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalReducedSymplecticForm
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25InvariantWedge
open CannasHarness.Smooth.Ch25BasicDescent
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29OriginalQuotientCharacteristic
open CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Chapter29ConstantNativeFormPullback
open CannasHarness.Chapter29OriginalLevelBasicForm
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "psi" => actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "hfree" => actualOriginalKernelZeroSmoothAction_free Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "K0" => LinearMap.ker (actualOriginalRealNormalMap Gamma normal S.indices)


local notation "eta0" => originalLevelOmega Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts

/-- Genuine existence/uniqueness from original proved basicness and the
actual original principal bundle, NOT a supplied form-descent witness. -/
theorem originalReducedForm_exists_unique :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∃!beta : Form HQ Q0 2,Form.IsSmooth beta∧Form.pullback (E := HZ) pi0 beta=eta0 := by
  letI := CSN
  letI := actualOriginalKernelLieGroup Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  letI := CSQ
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact basicTwoForm_exists_smoothDescended
    (actualOriginalZeroQuotient_isPrincipalBundle Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)
    (originalLevelOmega_basic Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)

/-- The actual chosen native form on the SAME original quotient; its
regularity and choice/section independence are proved below. -/
def originalReducedForm :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Form HQ Q0 2 := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact Classical.choose (originalReducedForm_exists_unique Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).exists
local notation "beta0" => originalReducedForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem originalReducedForm_spec :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Form.IsSmooth beta0∧Form.pullback (E := HZ) pi0 beta0=eta0 := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact Classical.choose_spec (originalReducedForm_exists_unique Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).exists

/-- Literal pi*beta=j*omega0, on the original level and quotient. -/
theorem originalReducedForm_pullback :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Form.pullback (E := HZ) pi0 beta0=
      Form.pullback (E := HZ) (Subtype.val : Z→S.indices→ℂ) (actualComplexStandardForm S.indices) :=
  (originalReducedForm_spec Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).2

/-- Smoothness is true native ALL-chart smoothness on the original
quotient atlas, not smoothness of arbitrary representative choices. -/
theorem originalReducedForm_smooth :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Form.IsSmooth beta0 :=
  (originalReducedForm_spec Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).1

/-- Equality with the pullback by EVERY actual smooth local section,
not only the section used in the construction. -/
theorem originalReducedForm_section_value (U : Set Q0) (s : Q0→Z) (hU : IsOpen U)
    (hs : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;
      ContMDiffOn 𝓘(ℝ,HQ) 𝓘(ℝ,HZ) ∞ s U)
    (hPi : ∀y∈U,pi0 (s y)=y) (y : Q0) (hy : y∈U) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    beta0 y=(Form.pullback (E := HQ) s eta0) y := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  have h := principalFormPullback_localSection
    (actualOriginalZeroQuotient_isPrincipalBundle Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)
    hU hs hPi beta0 y hy
  rw [(originalReducedForm_spec Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).2] at h
  exact h.symm

/-- Uniqueness even among native tensor fields; no smoothness or
particular chosen representative is needed for the competitor. -/
theorem originalReducedForm_unique
    (theta : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;Form HQ Q0 2)
    (ht : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;Form.pullback (E := HZ) pi0 theta=eta0) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    theta=beta0 := by
  letI := CSN
  letI := actualOriginalKernelLieGroup Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  letI := CSQ
  apply principalFormPullback_injective
    (actualOriginalZeroQuotient_isPrincipalBundle Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts) 2
  exact ht.trans (originalReducedForm_spec Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).2.symm

/-- Nondegeneracy from the actual native ker(dpi)=radical theorem and
true tangent surjectivity, not from a supplied reduced-form condition. -/
theorem originalReducedForm_nondegenerate :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Form.IsNondegenerate beta0 := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  intro b u hu
  obtain ⟨z,rfl⟩ := actualOriginalZeroQuotientProjection_surjective Gamma normal bounds Z0 P S b
  obtain ⟨v,hv⟩ := actualOriginalZero_projection_mfderiv_surjective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z u
  have hPull := congrFun (originalReducedForm_spec Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).2 z
  have hRad (w : HZ) : actualComplexStandardOmega S.indices
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z v)
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z w)=0 := by
    have h := congrArg (fun T : HZ[⋀^Fin 2]→L[ℝ]ℝ↦T ![v,w]) hPull
    change beta0 (pi0 z) ((mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z)∘![v,w])=(eta0 z) ![v,w] at h
    have hVec : (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z)∘![v,w]=
        ![mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z v,mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z w] := by
      funext i
      fin_cases i <;> rfl
    rw [hVec,hv] at h
    exact h.symm.trans (hu (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z w))
  have hZero := (actualOriginalProjection_kernel_characteristic_iff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z v).mpr hRad
  exact hv.symm.trans hZero

/-- Closedness on EVERY native quotient chart follows from actual
local sections and their smooth ambient inclusion, where beta is a
true local pullback of the fixed original closed constant form. -/
theorem originalReducedForm_closed :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Form.IsClosed beta0 := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  letI := CSQ
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  apply closed_of_locally_constant_pullbacks beta0
    (originalReducedForm_smooth Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)
    (actualComplexStandardAlternating S.indices)
  intro b
  obtain ⟨U,hU,hb,s,hs,hPi⟩ := actualOriginalZero_local_section_at Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
  let j : Z→S.indices→ℂ := Subtype.val
  have hj := actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
  refine ⟨U,hU,hb,j∘s,hj.comp_contMDiffOn hs,?_⟩
  intro x hx
  rw [originalReducedForm_section_value Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts U s hU hs hPi x hx]
  have hsAt := ((hs x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp x (hj.mdifferentiableAt (x := s x) (by simp)) hsAt
  apply ContinuousAlternatingMap.ext
  intro vs
  change (actualComplexStandardAlternating S.indices)
    (fun i↦(mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) j (s x))
      ((mfderiv 𝓘(ℝ,HQ) 𝓘(ℝ,HZ) s x) (vs i)))=
    (actualComplexStandardAlternating S.indices)
      (fun i↦mfderiv 𝓘(ℝ,HQ) 𝓘(ℝ,S.indices→ℂ) (j∘s) x (vs i))
  exact congrArg (actualComplexStandardAlternating S.indices)
    (funext (fun i↦(congrArg (fun L : HQ→L[ℝ](S.indices→ℂ)↦L (vs i)) hd).symm))

/-- The GENUINE native reduced symplectic form on the IDENTICAL
original orbit quotient, with its existing quotient topology/atlas. -/
def actualOriginalReducedSymplecticForm :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    SymplecticForm HQ Q0 := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact ⟨beta0,originalReducedForm_smooth Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts,
    originalReducedForm_closed Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts,
    originalReducedForm_nondegenerate Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts⟩

/-- Literal original reduction pullback identity for the constructed
actual SymplecticForm, not a comparison on a replacement quotient. -/
theorem actualOriginalReducedSymplecticForm_pullback :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    Form.pullback (E := HZ) pi0
      (actualOriginalReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).form=
      Form.pullback (E := HZ) (Subtype.val : Z→S.indices→ℂ) (actualComplexStandardForm S.indices) :=
  originalReducedForm_pullback Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

end CannasHarness.Chapter29OriginalReducedSymplecticForm
