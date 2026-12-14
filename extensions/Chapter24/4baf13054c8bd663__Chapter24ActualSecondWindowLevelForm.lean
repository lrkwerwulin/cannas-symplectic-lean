import CannasHarness.Chapter24ActualSecondWindowResidualAction
import CannasHarness.Chapter24ActualLevelRadicalLinear
import CannasHarness.Chapter24ActualSmoothQuotientDescent

/-! The true restricted first reduced form on the literal second
level is invariant under the same lifted residual action, and its
radical is precisely the range of the actual lifted generators. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSecondWindowLevelForm
open Ch24ActualFirstLevelOrbitChart Ch24ActualFirstOrbitSmoothAtlas Ch24NativeNormalResidualDual
open Ch24ActualFirstWindowResidualMomentFactor Ch24ActualFirstWindowResidualSmoothAction
open Ch24ActualFirstWindowResidualMomentSmooth Ch24ActualFirstOrbitSymplecticForm
open Ch24ActualFirstWindowResidualHamiltonian Ch24ActualFirstWindowResidualSymplectic
open Ch24ActualSecondWindowLevel Ch24ActualSecondWindowResidualAction
open Ch24ActualLevelRadicalLinear Ch24ActualSmoothQuotientDescent

variable {C D E H G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [N.Normal] [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H) (hN : IsClosed (N : Set G))
  (hψ : ψ.IsSymplectic w)

local notation "QG" => G ⧸ N
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N e.smoothInclusion
local notation "ν" => actualFirstWindowResidualMoment ψ w μ hm N e
local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IDual" => 𝓘(ℝ,H →L[ℝ] ℝ)
local notation "P" => NativeSecondWindowLevel ψ w μ hm N e
local notation "K₂" => NativeSecondWindowLevelModel C E H
local notation "IK₂" => 𝓘(ℝ,K₂)
local notation "i" => (Subtype.val : P → Q)
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N e.smoothInclusion hN
local notation "AM" => actualFirstOrbitIsManifold ψ w μ hm N e.smoothInclusion hN
local notation "γ" => actualFirstWindowResidualSmoothAction ψ w μ hm N e hN
local notation "δ" => actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ
local notation "A₂" => actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
local notation "geo" => actual_secondWindowLevel_inclusion_geometry ψ w μ hm N e hN hψ
local notation "red" => actualFirstOrbitSymplecticForm ψ w μ hm N e.smoothInclusion hN hψ

/-- Literal differential-form pullback along the actual inclusion Z→Q. -/
def actualSecondWindowLevelForm :
    letI := A₂
    Form K₂ P 2 := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  letI := A₂
  exact Form.pullback (E := K₂) i (red).form

local notation "Ω" => actualSecondWindowLevelForm ψ w μ hm N e hN hψ

/-- Continuous linear map of the genuine lifted fundamental directions
on the same level atlas. -/
def actualSecondWindowLevelGeneratorMap (p : P) : H →L[ℝ] K₂ := by
  letI := A₂
  exact mfderiv IH IK₂ (fun g : QG ↦ (δ).action g p) 1

local notation "S" => actualSecondWindowLevelGeneratorMap ψ w μ hm N e hN hψ

theorem actual_secondWindowLevel_form_eval (p : P) (u v : K₂) :
    letI := AQ
    letI := AM
    letI := A₂
    Form.eval₂ Ω p u v = Form.eval₂ (red).form (i p)
      (mfderiv IK₂ IF i p u) (mfderiv IK₂ IF i p v) := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  letI := A₂
  change (red).form (i p) (fun j ↦ mfderiv IK₂ IF i p (![u,v] j)) =
    (red).form (i p) ![mfderiv IK₂ IF i p u,mfderiv IK₂ IF i p v]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem actual_secondWindowLevel_generator_hamilton_pairing (p : P) (X : H) (v : F) :
    letI := AQ
    letI := AM
    letI := A₂
    let B : F →L[ℝ] (H →L[ℝ] ℝ) := mfderiv IF IDual ν (i p)
    B v X = Form.eval₂ (red).form (i p) (mfderiv IK₂ IF i p (S p X)) v := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  letI := A₂
  let ev := ContinuousLinearMap.apply ℝ ℝ X
  have hev : ContMDiff IDual IR ∞ ev := ev.contMDiff
  have hs := actual_firstWindowResidualMoment_smooth ψ w μ hm N e hN
  have hd := mfderiv_comp (I := IF) (I' := IDual) (I'' := IR) (i p)
    (hev.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  rw [ev.mfderiv_eq] at hd
  have hp := (DFunLike.congr_fun hd v).symm.trans
    (actual_firstWindowResidualMoment_hamiltonDifferential ψ w μ hm N e hN hψ X (i p) v)
  have hg := actual_secondWindowResidualAction_generator ψ w μ hm N e hN hψ X p
  exact hp.trans (congrArg (fun u : F ↦ Form.eval₂ (red).form (i p) u v) hg.symm)

/-- The radical of the actual restricted tensor is exactly the
genuine lifted residual action's infinitesimal directions. -/
theorem actual_secondWindowLevel_form_radical (p : P) :
    letI := A₂
    {u : K₂ | ∀ v : K₂, Form.eval₂ Ω p u v = 0} = range (S p) := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  letI := A₂
  let J : K₂ →L[ℝ] F := mfderiv IK₂ IF i p
  let B : F →L[ℝ] (H →L[ℝ] ℝ) := mfderiv IF IDual ν (i p)
  have hn : ∀ u : F, (∀ v : F, (red).form (i p) ![u,v] = 0) → u = 0 :=
    (red).isSymplectic.2.2 (i p)
  let Ωp : F [⋀^Fin 2]→L[ℝ] ℝ := (red).form (i p)
  have h := native_pullback_radical_eq_generator_range Ωp hn J B (S p)
    ((geo).2.2.2 p).1 ((geo).2.2.2 p).2
    (actual_secondWindowLevel_rank ψ w μ hm N e hN hψ p)
    (fun X v ↦ actual_secondWindowLevel_generator_hamilton_pairing ψ w μ hm N e hN hψ p X v)
  ext u
  rw [← h]
  exact forall_congr' (fun v ↦ eq_iff_iff.mp (congrArg (fun x : ℝ ↦ x = 0)
    (actual_secondWindowLevel_form_eval ψ w μ hm N e hN hψ p u v)))

/-- All genuine residual group elements preserve this same pullback
by inclusion equivariance and native functoriality. -/
theorem actual_secondWindowLevel_form_invariant (g : QG) :
    letI := A₂
    Form.pullback ((δ).action g) Ω = Ω := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  letI := A₂
  letI : IsManifold IK₂ ∞ P := actual_secondWindowLevel_isManifold ψ w μ hm N e hN hψ
  let a : P → P := (δ).action g
  let b : Q → Q := (γ).action g
  let η : Form F Q 2 := (red).form
  have ha : ContMDiff IK₂ IK₂ ∞ a := (δ).smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hb : ContMDiff IF IF ∞ b := (γ).smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hq : ContMDiff IK₂ IF ∞ i := (geo).2.1
  have he : i ∘ a = b ∘ i := funext (actual_secondWindowResidualAction_inclusion ψ w μ hm N e hN hψ g)
  have hInv := actual_firstWindowResidualAction_symplectic ψ w μ hm N e hN hψ g
  change Form.pullback (E := K₂) a (Form.pullback (E := K₂) i η) = Form.pullback (E := K₂) i η
  calc
    _ = Form.pullback (E := K₂) (i ∘ a) η := (stage_form_pullback_comp a i ha hq η).symm
    _ = Form.pullback (E := K₂) (b ∘ i) η := congrArg (fun f : P → Q ↦ Form.pullback (E := K₂) f η) he
    _ = Form.pullback (E := K₂) i (Form.pullback (E := F) b η) := stage_form_pullback_comp i b hq hb η
    _ = Form.pullback (E := K₂) i η := congrArg (Form.pullback (E := K₂) i) hInv

#print axioms actualSecondWindowLevelForm
#print axioms actualSecondWindowLevelGeneratorMap
#print axioms actual_secondWindowLevel_form_eval
#print axioms actual_secondWindowLevel_generator_hamilton_pairing
#print axioms actual_secondWindowLevel_form_radical
#print axioms actual_secondWindowLevel_form_invariant
end CannasHarness.Smooth.Ch24ActualSecondWindowLevelForm

