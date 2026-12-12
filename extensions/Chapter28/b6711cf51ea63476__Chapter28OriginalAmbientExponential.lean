import CannasHarness.Chapter28RawOriginalToricFixedPoint
import CannasHarness.Chapter28ActualNativeOneParameterSmooth
import CannasHarness.Chapter28NativeLinearJetComposition

/-! A genuinely native original-G smooth exponential and full integer
period basis on the AMBIENT D, constructed at a proved original fixed
point. Comparing arbitrary local stabilizer exponentials remains separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28OriginalAmbientExponential

variable {D0 G0 : Type*} [NormedAddCommGroup D0] [NormedSpace ℝ D0]
  [Group G0] [TopologicalSpace G0] [ChartedSpace D0 G0]

/-- Exact original tangent and group, not an assumed integral model. -/
structure NativeAmbientPeriodData (D0 G0 : Type*) [NormedAddCommGroup D0] [NormedSpace ℝ D0]
    [Group G0] [TopologicalSpace G0] [ChartedSpace D0 G0] where
  dimension : ℕ
  exponential : D0→G0
  zero : exponential 0=1
  add : ∀a b,exponential (a+b)=exponential a*exponential b
  smooth : ContMDiff 𝓘(ℝ,D0) 𝓘(ℝ,D0) ∞ exponential
  native_jet : mfderiv 𝓘(ℝ,D0) 𝓘(ℝ,D0) exponential 0=ContinuousLinearMap.id ℝ D0
  onto : Function.Surjective exponential
  lattice : AddSubgroup D0
  lattice_iff : ∀b,b∈lattice ↔ exponential b=1
  realBasis : Basis (Fin dimension) ℝ D0
  integralBasis : Basis (Fin dimension) ℤ lattice
  basis_values : ∀i,(integralBasis i).val=realBasis i

/-- The literal native inclusion is the equivalence when K=all D. -/
def nativeTopSubmoduleEquiv {D0 : Type*} [NormedAddCommGroup D0] [NormedSpace ℝ D0]
    [FiniteDimensional ℝ D0] (K : Submodule ℝ D0) (hK : K=⊤) : K≃L[ℝ]D0 where
  toFun := Subtype.val
  invFun b := ⟨b,by rw [hK]; trivial⟩
  left_inv b := Subtype.ext rfl
  right_inv b := rfl
  map_add' a b := rfl
  map_smul' a b := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

theorem nativeTopSubmoduleEquiv_apply {D0 : Type*} [NormedAddCommGroup D0] [NormedSpace ℝ D0]
    [FiniteDimensional ℝ D0] (K : Submodule ℝ D0) (hK : K=⊤) (b : K) :
    nativeTopSubmoduleEquiv K hK b=b.val := rfl

open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualNativeAngularWeights
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28NativeCharacterCoordinates
open CannasHarness.Chapter28ActualCharacterNativeFullRank
open CannasHarness.Chapter28CircleProductOpenImage
open CannasHarness.Chapter28ActualFullStabilizerProductTorus
open CannasHarness.Chapter28ActualCircleProductPeriods
open CannasHarness.Chapter28ActualNativeStabilizerExponential
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (F : ActualOrbitLocalFactorization ψ p)
local notation "N" => NativeHermitianModel (actualSliceHermitianData eta S)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "rhoN" => actualHermitianSliceUnitaryRepresentation eta hPres S


variable [IsMulCommutative G]
local notation "hcN" => actualHermitianSliceUnitaryRepresentation_orbit_continuous eta hPres S
local notation "eN" => nativeTrueCharacterOrthonormalBasis rhoN hcN




variable [FiniteDimensional ℝ D] [PreconnectedSpace M]
  (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
  (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E)




local notation "A" => actualNativeAngularDerivativeEquiv eta hPres S F hEff hHalf
local notation "Q" => (Fin (Module.finrank ℂ N)→ℝ)


open CannasHarness.Chapter28ActualNativePeriodLattice
open CannasHarness.Chapter28ActualNativeExponentialGerm
open CannasHarness.Chapter28ActualNativeOneParameterSmooth
open CannasHarness.Chapter28NativeKernelTopFixedPoint

def actualOriginalAmbientExponential (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) (b : D) : G :=
  (actualNativeStabilizerExponential eta hPres S F hEff hHalf ((nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm b)).val

theorem actualOriginalAmbientExponential_zero (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) :
    actualOriginalAmbientExponential eta hPres S F hEff hHalf hK 0=1 := by
  change (actualNativeStabilizerExponential eta hPres S F hEff hHalf ((nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm 0)).val=1
  rw [map_zero,actualNativeStabilizerExponential_zero]
  rfl

theorem actualOriginalAmbientExponential_add (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) (a b : D) :
    actualOriginalAmbientExponential eta hPres S F hEff hHalf hK (a+b)=
      actualOriginalAmbientExponential eta hPres S F hEff hHalf hK a*
      actualOriginalAmbientExponential eta hPres S F hEff hHalf hK b := by
  change (actualNativeStabilizerExponential eta hPres S F hEff hHalf ((nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm (a+b))).val=_
  rw [map_add,actualNativeStabilizerExponential_add]
  rfl

theorem actualOriginalAmbientExponential_smooth (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (actualOriginalAmbientExponential eta hPres S F hEff hHalf hK) :=
  (actualNativeStabilizerExponential_native_smooth eta hPres S F hEff hHalf).comp
    (nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm.contDiff.contMDiff

theorem actualOriginalAmbientExponential_native_jet (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) :
    mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (actualOriginalAmbientExponential eta hPres S F hEff hHalf hK) 0=
      ContinuousLinearMap.id ℝ D := by
  let L : D→L[ℝ]K := (nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm.toContinuousLinearMap
  have h := CannasHarness.Chapter28NativeLinearJetComposition.actual_native_comp_linear_jet
    (fun b : K ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf b).val)
    (actualNativeStabilizerExponential_native_smooth eta hPres S F hEff hHalf) L (K).subtypeL
    (actualNativeStabilizerExponential_native_jet eta hPres S F hEff hHalf)
  change (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D)
    ((fun b : K ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf b).val) ∘ L) 0 : D→L[ℝ]D)=
      ContinuousLinearMap.id ℝ D
  exact h.trans (by
    ext b
    exact (nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).apply_symm_apply b)


/-- Even surjectivity is constructed, using the true full stabilizer
and literal standard Circle exponential, not an assumed Lie theorem. -/
theorem actualOriginalAmbientExponential_surjective [PreconnectedSpace G] (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) :
    Function.Surjective (actualOriginalAmbientExponential eta hPres S F hEff hHalf hK) := by
  intro g
  have hg : g∈ψ.stabilizer p := actual_fixed_point_of_native_kernel_top hK g
  let gh : ↥(ψ.stabilizer p) := ⟨g,hg⟩
  let z := actualOrthonormalCharacterHom eta hPres S gh
  let a : Fin (Module.finrank ℂ N)→ℝ := fun i ↦ Complex.arg (z i).val
  let b : K := (A).symm a
  refine ⟨(nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK) b,?_⟩
  change (actualNativeStabilizerExponential eta hPres S F hEff hHalf ((nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm ((nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK) b))).val=g
  rw [(nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm_apply_apply]
  have he : actualNativeStabilizerExponential eta hPres S F hEff hHalf b=gh := by
    apply actualFullStabilizerCharacterHom_injective eta hPres S hEff
    rw [actualNativeStabilizerExponential_coordinates]
    change nativeCircleProductExp ((A) ((A).symm a))=z
    rw [(A).apply_symm_apply]
    funext i
    exact Circle.exp_arg (z i)
  exact congrArg Subtype.val he

def actualOriginalAmbientExponentialAddHom (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) : D→+Additive G where
  toFun b := Additive.ofMul (actualOriginalAmbientExponential eta hPres S F hEff hHalf hK b)
  map_zero' := actualOriginalAmbientExponential_zero eta hPres S F hEff hHalf hK
  map_add' := actualOriginalAmbientExponential_add eta hPres S F hEff hHalf hK

def actualOriginalAmbientPeriodLattice (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) : AddSubgroup D :=
  (actualOriginalAmbientExponentialAddHom eta hPres S F hEff hHalf hK).ker

theorem actualOriginalAmbientPeriodLattice_iff (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) (b : D) :
    b∈actualOriginalAmbientPeriodLattice eta hPres S F hEff hHalf hK ↔
      actualOriginalAmbientExponential eta hPres S F hEff hHalf hK b=1 := Iff.rfl

/-- Transport the actual full period kernel, not an arbitrary finite
rank subgroup that is merely known to lie in it. -/
def actualOriginalAmbientPeriodEquiv (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) :
    ↥(actualNativePeriodLattice eta hPres S F hEff hHalf)≃+
      ↥(actualOriginalAmbientPeriodLattice eta hPres S F hEff hHalf hK) where
  toFun b := ⟨(nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK) b.val,by
    change (actualNativeStabilizerExponential eta hPres S F hEff hHalf ((nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm ((nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK) b.val))).val=1
    rw [(nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm_apply_apply]
    have hb : actualNativeStabilizerExponential eta hPres S F hEff hHalf b.val=1 := b.property
    exact congrArg Subtype.val hb⟩
  invFun b := ⟨(nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm b.val,by
    change actualNativeStabilizerExponential eta hPres S F hEff hHalf ((nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm b.val)=1
    apply Subtype.ext
    exact b.property⟩
  left_inv b := Subtype.ext ((nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).symm_apply_apply b.val)
  right_inv b := Subtype.ext ((nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).apply_symm_apply b.val)
  map_add' a b := Subtype.ext ((nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).map_add a.val b.val)

def actualOriginalAmbientIntegralBasis (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) :
    Basis (Fin (Module.finrank ℂ N)) ℤ (actualOriginalAmbientPeriodLattice eta hPres S F hEff hHalf hK) :=
  (actualNativeIntegralPeriodBasis eta hPres S F hEff hHalf).map
    (actualOriginalAmbientPeriodEquiv eta hPres S F hEff hHalf hK).toIntLinearEquiv

def actualOriginalAmbientRealBasis (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) : Basis (Fin (Module.finrank ℂ N)) ℝ D :=
  (actualNativePeriodRealBasis eta hPres S F hEff hHalf).map (nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK).toLinearEquiv

theorem actualOriginalAmbientIntegralBasis_val (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) (i : Fin (Module.finrank ℂ N)) :
    (actualOriginalAmbientIntegralBasis eta hPres S F hEff hHalf hK i).val=
      actualOriginalAmbientRealBasis eta hPres S F hEff hHalf hK i := by
  change (nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK) (actualNativeIntegralPeriodBasis eta hPres S F hEff hHalf i).val=
    (nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := ψ) (p := p)) hK) (actualNativePeriodRealBasis eta hPres S F hEff hHalf i)
  rw [actualNativeIntegralPeriodBasis_val]

/-- Actual ambient original-G period data from a full native kernel;
raw original geometry will construct that full kernel internally. -/
def actualOriginalAmbientPeriodData [PreconnectedSpace G] (hK : nativeOrbitKernel (ψ := ψ) (p := p)=⊤) : NativeAmbientPeriodData D G where
  dimension := Module.finrank ℂ N
  exponential := actualOriginalAmbientExponential eta hPres S F hEff hHalf hK
  zero := actualOriginalAmbientExponential_zero eta hPres S F hEff hHalf hK
  add := actualOriginalAmbientExponential_add eta hPres S F hEff hHalf hK
  smooth := actualOriginalAmbientExponential_smooth eta hPres S F hEff hHalf hK
  native_jet := actualOriginalAmbientExponential_native_jet eta hPres S F hEff hHalf hK
  onto := actualOriginalAmbientExponential_surjective eta hPres S F hEff hHalf hK
  lattice := actualOriginalAmbientPeriodLattice eta hPres S F hEff hHalf hK
  lattice_iff := actualOriginalAmbientPeriodLattice_iff eta hPres S F hEff hHalf hK
  realBasis := actualOriginalAmbientRealBasis eta hPres S F hEff hHalf hK
  integralBasis := actualOriginalAmbientIntegralBasis eta hPres S F hEff hHalf hK
  basis_values := actualOriginalAmbientIntegralBasis_val eta hPres S F hEff hHalf hK

end CannasHarness.Chapter28OriginalAmbientExponential
