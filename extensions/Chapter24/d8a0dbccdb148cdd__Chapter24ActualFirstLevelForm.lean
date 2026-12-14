import CannasHarness.Chapter24ActualLevelRadicalLinear
import CannasHarness.Chapter24ActualFirstLevelNormalAction

/-! Cannas §24.3 b010: the pullback of the original two-form to the
unchanged actual first zero level has exactly the actual subgroup
directions as its radical. No orbit quotient is installed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelForm

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelNormal
open Ch24ActualOpenLevel Ch24NativeMomentRestriction Ch24ActualLevelRadicalLinear
open Ch24NativeNormalResidualDual Ch24ActualFreeOrbit Ch30ActualSliceLevelAtlas

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

local notation "W" => actualFirstWindowOpen ψ w μ hm
local notation "IC" => 𝓘(ℝ,C)
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "ICdual" => 𝓘(ℝ,C →L[ℝ] ℝ)
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "μN" => restrictedMoment (C := C) N.subtype μ
local notation "j" => actualOpenLevelInclusion W μN 0
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "GEO" => actual_firstWindowLevel_geometry ψ w μ hm N hi
local notation "α" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "ψN" => restrictedSmoothAction (C := C) N.subtype hi ψ

/-- Literal pullback using the actual level inclusion and native
differential, not a form on a prospective quotient. -/
def actualFirstLevelForm :
    letI := A
    Form K L 2 := by
  letI := A
  exact Form.pullback (E := K) j w.form

local notation "Ω" => actualFirstLevelForm ψ w μ hm N hi

/-- The differential at one of the literal lifted subgroup orbit map. -/
def actualFirstLevelGeneratorMap (p : L) : C →L[ℝ] K :=
  letI := A
  mfderiv IC IK (fun n : N ↦ (α).action n p) 1

local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi

theorem actual_firstLevel_form_eval (p : L) (u v : K) :
    letI := A
    Form.eval₂ Ω p u v = Form.eval₂ w.form (j p)
      (mfderiv IK IE j p u) (mfderiv IK IE j p v) := by
  letI := A
  change (w.form (j p)) (fun i ↦ mfderiv IK IE j p (![u,v] i)) =
    (w.form (j p)) ![mfderiv IK IE j p u,mfderiv IK IE j p v]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The full covector-valued derivative satisfies the component
Hamilton identity on the actual included level generators. -/
theorem actual_firstLevel_native_generator_pairing (p : L) (X : C) (v : E) :
    letI := A
    let B : E →L[ℝ] (C →L[ℝ] ℝ) := mfderiv IE ICdual μN (j p)
    B v X =
      Form.eval₂ w.form (j p) (mfderiv IK IE j p (S p X)) v := by
  letI := A
  have hmN := restrictedMoment_isMomentMap N.subtype ψ μ hi w hm
  let ev := ContinuousLinearMap.apply ℝ ℝ X
  have hev : ContMDiff ICdual 𝓘(ℝ,ℝ) ∞ ev := ev.contMDiff
  have hd := mfderiv_comp (I := IE) (I' := ICdual) (I'' := 𝓘(ℝ,ℝ)) (j p)
    (hev.mdifferentiableAt (by simp)) (hmN.smooth.mdifferentiableAt (by simp))
  rw [ev.mfderiv_eq] at hd
  have hp := (DFunLike.congr_fun hd v).symm.trans (hmN.hamiltonian X (j p) v)
  have hg := actual_firstLevel_subgroup_generator ψ w μ hm N hi X p
  have hgN := restrictedSmoothAction_fundamental N.subtype ψ hi X (j p)
  change (mfderiv IK IE j p) (S p X) =
    ψ.fundamental (restrictionIdentityDerivative (C := C) (D := D) N.subtype X) (j p) at hg
  exact hp.trans (congrArg (fun u : E ↦ Form.eval₂ w.form (j p) u v) (hgN.trans hg.symm))

/-- Equality of the actual pullback radical and actual generator
range, at every point of the unchanged first-window level. -/
theorem actual_firstLevel_form_radical (p : L) :
    letI := A
    {u : K | ∀ v : K, Form.eval₂ Ω p u v = 0} = range (S p) := by
  letI := A
  let J : K →L[ℝ] E := mfderiv IK IE j p
  let B : E →L[ℝ] (C →L[ℝ] ℝ) := mfderiv IE ICdual μN (j p)
  have hn : ∀ u : E, (∀ v : E, (w.form (j p)) ![u,v] = 0) → u = 0 :=
    w.isSymplectic.2.2 (j p)
  let Ωp : E [⋀^Fin 2]→L[ℝ] ℝ := w.form (j p)
  have h := native_pullback_radical_eq_generator_range Ωp hn J B (S p)
    ((GEO).2.2.2.2 p).1 ((GEO).2.2.2.2 p).2
    (actual_firstWindowLevel_rank ψ w μ hm N hi p)
    (fun X v ↦ actual_firstLevel_native_generator_pairing ψ w μ hm N hi p X v)
  ext u
  rw [← h]
  exact forall_congr' (fun v ↦ eq_iff_iff.mp (congrArg (fun x : ℝ ↦ x = 0)
    (actual_firstLevel_form_eval ψ w μ hm N hi p u v)))

/-- The radical's exact parametrization has no residual kernel:
the actual lifted subgroup action is free on the same level. -/
theorem actual_firstLevel_generator_injective (p : L) :
    Injective (S p) := by
  letI := A
  letI : IsManifold IK ∞ L := (GEO).1
  exact actualFreeOrbitGenerator_injective α p (fun n ↦ actual_firstLevel_subgroup_action_free ψ w μ hm N hi n p)

private theorem native_form_invariance_of_fixed_tangent
    (a : L → L) (g : G) (hψ : ψ.IsSymplectic w)
    (hp : ∀ p, j (a p) = ψ.action g (j p))
    (hd : letI := A
      ∀ (p : L) (u : K), mfderiv IK IE j (a p) (mfderiv IK IK a p u) =
        mfderiv IE IE (ψ.action g) (j p) (mfderiv IK IE j p u)) :
    letI := A
    Form.pullback a Ω = Ω := by
  letI := A
  funext p
  apply ContinuousAlternatingMap.ext
  intro vs
  let ds : Fin 2 → E := fun i ↦ mfderiv IK IE j p (vs i)
  have hvec := funext (fun i : Fin 2 ↦ hd p (vs i))
  change (w.form (j (a p))) (fun i ↦ mfderiv IK IE j (a p) (mfderiv IK IK a p (vs i))) =
    (w.form (j p)) ds
  exact (congrArg₂ (fun (x : M) (us : Fin 2 → E) ↦ w.form x us) (hp p) hvec).trans
    (congrArg (fun η : Form E M 2 ↦ η (j p) ds) (hψ g))

/-- A true ambient symplectic action gives equality of the actual
restricted forms for every subgroup element, not merely for a flow. -/
theorem actual_firstLevel_form_subgroup_invariant (hψ : ψ.IsSymplectic w) (n : N) :
    letI := A
    Form.pullback ((α).action n) Ω = Ω := by
  letI := A
  exact native_form_invariance_of_fixed_tangent ψ w μ hm N hi ((α).action n) n.val hψ
    (actual_firstLevel_subgroup_action_ambient ψ w μ hm N hi n)
    (actual_firstLevel_subgroup_fixed_tangent ψ w μ hm N hi n)

variable {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [N.Normal] [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D F)

omit hi in
/-- With the genuine prior normal-lift hypotheses, every original
group element preserves this very same pullback form. -/
theorem actual_firstLevel_form_full_invariant (hψ : ψ.IsSymplectic w) (g : G) :
    letI := actualFirstWindowLevelAtlas ψ w μ hm N e.smoothInclusion
    Form.pullback ((actualFirstLevelFullSmoothAction ψ w μ hm N e).action g)
      (actualFirstLevelForm ψ w μ hm N e.smoothInclusion) =
        actualFirstLevelForm ψ w μ hm N e.smoothInclusion := by
  letI := actualFirstWindowLevelAtlas ψ w μ hm N e.smoothInclusion
  exact native_form_invariance_of_fixed_tangent ψ w μ hm N e.smoothInclusion
    ((actualFirstLevelFullSmoothAction ψ w μ hm N e).action g) g hψ
    (actual_firstLevel_full_action_ambient ψ w μ hm N e g)
    (actual_firstLevel_full_fixed_tangent ψ w μ hm N e g)

#print axioms actual_firstLevel_form_eval
#print axioms actual_firstLevel_native_generator_pairing
#print axioms actual_firstLevel_form_radical
#print axioms actual_firstLevel_generator_injective
#print axioms actual_firstLevel_form_subgroup_invariant
#print axioms actual_firstLevel_form_full_invariant
end CannasHarness.Smooth.Ch24ActualFirstLevelForm

