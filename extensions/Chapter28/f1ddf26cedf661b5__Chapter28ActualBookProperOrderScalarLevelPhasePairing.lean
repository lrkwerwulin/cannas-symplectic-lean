import CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing
import CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircleNative

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhasePairing
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircleNative

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- The original ambient pairing is preserved by each literal time of
the original signed clock. This is stronger than preservation by the
single fixing rational phase. It concerns no quotient object. -/
def actualBookOriginalClockPreservesPairing (z : Fin n → ℤ)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∀ (t : ℝ) (x : M) (u v : E),
    let g := fun y : M => actualBookUnitCircleRealAction z (t,y)
    let J : E →L[ℝ] E := mfderiv IE IE g x
    Ω (g x) (J u) (J v) = Ω x u v

/-- Original full-torus preservation, if supplied in native
pointwise form, restricts literally to this signed real clock. -/
theorem actualBookOriginalClockPreservesPairing_of_ambientTorus (z : Fin n → ℤ)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hInv : ∀ (a : T) (x : M) (u v : E),
      let f := fun y : M => a • y
      let J : E →L[ℝ] E := mfderiv IE IE f x
      Ω (f x) (J u) (J v) = Ω x u v) :
    actualBookOriginalClockPreservesPairing z Ω :=
  fun t x u v => hInv (actualBookUnitCircleAlong z (actualBookUnitCircleClock t)) x u v

/-- In particular the formerly used fixing phase is a special case
of all-time ambient preservation, with exactly its original time. -/
theorem actualBookOriginalClockPreservesPairing_fixingPhase (z : Fin n → ℤ) (m : ℕ)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (hPres : actualBookOriginalClockPreservesPairing z Ω) :
    actualBookProperOrderPhasePreserves z m Ω :=
  fun x u v => hPres (((1:ℤ):ℝ)/(m:ℝ)) x u v

variable [FiniteDimensional ℝ E] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [T2Space M] [CompactSpace M]

/-- The same actual effective phase, via any real representative,
acts smoothly on the exact original level and preserves its literal
pullback pairing. The pullback claim is derived by differentiating the
physical equivariance identity, not assumed on the scalar level. -/
theorem actualBookProperOrderScalarLevelPhase_smooth_preserves_pairing
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (hPres : actualBookOriginalClockPreservesPairing z Ω)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    let IK := 𝓘(ℝ,Kq)
    let W := actualBookProperOrderScalarLevelPairing z m hm hAct μ hμ Ω hHam hΩ hND p q
    ∀ a : AddCircle (1/(m:ℝ)), let f := fun r : L => a +ᵥ r
      ContMDiff IK IK ∞ f ∧
      ∀ (r : L) (u v : Kq), let J : Kq →L[ℝ] Kq := mfderiv IK IK f r
        W (f r) (J u) (J v) = W r u v := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).1
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  let τ : ℝ := 1/(m:ℝ)
  let IK := 𝓘(ℝ,Kq)
  let W := actualBookProperOrderScalarLevelPairing z m hm hAct μ hμ Ω hHam hΩ hND p q
  dsimp only
  intro a
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective a
  have ha : (t : AddCircle τ) = a := ht
  let f := fun r : L => a +ᵥ r
  let Γ : ℝ × L → L := fun tr => tr.1 +ᵥ tr.2
  let fₜ := fun r : L => Γ (t,r)
  have hfEq : f = fₜ := by
    funext r
    change a +ᵥ r = t +ᵥ r
    rw [←ha]
    exact actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe z m hm hAct μ hμ Ω hHam hAlt p q t r
  have hΓ : ContMDiff (ModelWithCorners.prod IR IK) IK ∞ Γ :=
    (actualBookProperOrderScalarLevelRealAddAction_contMDiffVAdd z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q).contMDiff_vadd
  have hfₜ : ContMDiff IK IK ∞ fₜ := hΓ.comp (contMDiff_const.prodMk contMDiff_id)
  have hf : ContMDiff IK IK ∞ f := hfEq.symm ▸ hfₜ
  refine ⟨hf,?_⟩
  intro r u v
  let j : L → M := fun x => cyclicStratumComponentInclusion p (x:connectedComponent p)
  let φ : M → M := fun x => actualBookUnitCircleRealAction z (t,x)
  have hj : ContMDiff IK IE ∞ j := (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).2.2
  have hφ : ContMDiff IE IE ∞ φ :=
    (actualBookUnitCircleRealAction_contMDiff z hAct).comp (contMDiff_const.prodMk contMDiff_id)
  have hPhys (x : L) : j (f x) = φ (j x) :=
    (congrArg j (congrFun hfEq x)).trans
      (actualBookProperOrderScalarLevelRealAddAction_physical z m hm hAct μ hμ Ω hHam hAlt p q t x)
  let J : Kq →L[ℝ] Kq := mfderiv IK IK f r
  let K₀ : Kq →L[ℝ] E := mfderiv IK IE j r
  let K₁ : Kq →L[ℝ] E := mfderiv IK IE j (f r)
  let A : E →L[ℝ] E := mfderiv IE IE φ (j r)
  have hEq : j ∘ f = φ ∘ j := funext hPhys
  have hD₁ : mfderiv IK IE (j ∘ f) r = K₁.comp J :=
    mfderiv_comp r (hj.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have hD₀ : mfderiv IK IE (φ ∘ j) r = A.comp K₀ :=
    mfderiv_comp r (hφ.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have hJet : K₁.comp J = A.comp K₀ := by
    have h₀ : mfderiv IK IE (j ∘ f) r = A.comp K₀ := by rw [hEq]; exact hD₀
    exact hD₁.symm.trans h₀
  have hJet' (b : Kq) : K₁ (J b) = A (K₀ b) := congrArg (fun C : Kq →L[ℝ] E => C b) hJet
  change W (f r) (J u) (J v) = W r u v
  calc
    _ = Ω (j (f r)) (K₁ (J u)) (K₁ (J v)) :=
      actualBookProperOrderScalarLevelPairing_apply z m hm hAct μ hμ Ω hHam hΩ hND p q (f r) (J u) (J v)
    _ = Ω (φ (j r)) (A (K₀ u)) (A (K₀ v)) := by rw [hPhys r,hJet' u,hJet' v]
    _ = Ω (j r) (K₀ u) (K₀ v) := hPres t (j r) (K₀ u) (K₀ v)
    _ = W r u v :=
      (actualBookProperOrderScalarLevelPairing_apply z m hm hAct μ hμ Ω hHam hΩ hND p q r u v).symm

#print axioms actualBookOriginalClockPreservesPairing
#print axioms actualBookOriginalClockPreservesPairing_of_ambientTorus
#print axioms actualBookOriginalClockPreservesPairing_fixingPhase
#print axioms actualBookProperOrderScalarLevelPhase_smooth_preserves_pairing
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhasePairing
