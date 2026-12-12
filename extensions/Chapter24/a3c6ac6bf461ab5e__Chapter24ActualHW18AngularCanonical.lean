import CannasHarness.Chapter24ActualHW18NativeLiouvilleSmooth

/-! On every genuine angular chart of the fixed-j momentum level the
actual canonical two-form of the spherical pendulum has no angular
component. Its signed coefficient is the canonical dz ∧ dk. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Bundle ContinuousAlternatingMap
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
namespace CannasHarness.Smooth.Ch24HW18

local instance angularCanonicalFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
abbrev PendulumAngularModel := ℝ × (ℝ × ℝ)
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JA" => 𝓘(ℝ,PendulumAngularModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

theorem pendulumAngularModel_withCorners : JA = JT := by
  rw [← modelWithCornersSelf_prod,← modelWithCornersSelf_prod]

instance actualPendulumAngularCharts : ChartedSpace PendulumAngularModel PendulumAngularCoordinates := by
  change ChartedSpace (ModelProd ℝ (ModelProd ℝ ℝ)) (ℝ × (AxialHeightDomain × ℝ))
  infer_instance

theorem nativeModelAngularIsManifold : IsManifold JA ∞ PendulumAngularCoordinates := by
  rw [pendulumAngularModel_withCorners]
  change IsManifold ((JR).prod ((JR).prod JR)) ∞ (ℝ × (AxialHeightDomain × ℝ))
  infer_instance

attribute [local instance] nativeModelAngularIsManifold nativeModelPhaseIsManifold

def includeAngular (p : PendulumAngularCoordinates) : PendulumAngularModel := (p.1,p.2.1.val,p.2.2)

private theorem includeAngular_eq_extChart (p : PendulumAngularCoordinates) :
    (extChartAt JA p : PendulumAngularCoordinates → PendulumAngularModel) = includeAngular := by
  funext x
  change (chartAt PendulumAngularModel p) x = _
  change ((chartAt ℝ p.1) x.1,((chartAt ℝ p.2.1) x.2.1,(chartAt ℝ p.2.2) x.2.2)) = _
  rw [chartAt_self_eq,chartAt_self_eq,TopologicalSpace.Opens.chartAt_eq,chartAt_self_eq]
  rfl

theorem includeAngular_smooth : ContMDiff JA JA ∞ includeAngular := by
  intro p
  rw [← includeAngular_eq_extChart p]
  exact contMDiffAt_extChartAt (I := JA)

theorem includeAngular_mfderiv (p : PendulumAngularCoordinates) :
    mfderiv JA JA includeAngular p = ContinuousLinearMap.id ℝ PendulumAngularModel := by
  rw [← includeAngular_eq_extChart p]
  exact mfderiv_extChartAt_self

private def angularDTheta : PendulumAngularModel →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def angularDZ : PendulumAngularModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def angularDK : PendulumAngularModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def angularLinearCoefficient :
    PendulumAngularModel →L[ℝ] PendulumAngularModel [⋀^Fin 1]→L[ℝ] ℝ :=
  (scalarOneAlt PendulumAngularModel).comp (angularDK.smulRight angularDZ)

def angularModelLiouville (j : ℝ) : Form PendulumAngularModel PendulumAngularModel 1 :=
  fun q => scalarOneAlt PendulumAngularModel (j • angularDTheta) + angularLinearCoefficient q

theorem angularModelLiouville_smooth (j : ℝ) : (angularModelLiouville j).IsSmooth := by
  intro p
  rw [inChart_model]
  exact (contDiff_const.add angularLinearCoefficient.contDiff).contDiffOn

theorem angularModelLiouville_apply (j : ℝ) (q v : PendulumAngularModel) :
    angularModelLiouville j q ![v] = j * v.1 + q.2.2 * v.2.1 := rfl

theorem angularModelExterior_eval (j : ℝ) (q v w : PendulumAngularModel) :
    Form.eval₂ (Form.exteriorDerivative (angularModelLiouville j)) q v w =
      v.2.2 * w.2.1 - w.2.2 * v.2.1 := by
  let B := angularLinearCoefficient
  have hD : HasFDerivAt (angularModelLiouville j) B q :=
    B.hasFDerivAt.const_add (scalarOneAlt PendulumAngularModel (j • angularDTheta))
  let ev : (PendulumAngularModel [⋀^Fin 2]→L[ℝ]ℝ) → ℝ := fun D => D ![v,w]
  have h := congrArg ev (exteriorDerivative_model (E := PendulumAngularModel) (angularModelLiouville j) q)
  change Form.eval₂ (Form.exteriorDerivative (angularModelLiouville j)) q v w =
      extDeriv (angularModelLiouville j) q ![v,w] at h
  rw [h,extDeriv,hD.fderiv,alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have hv : Fin.removeNth (0 : Fin 2) (![v,w] : Fin 2 → PendulumAngularModel) = ![w] := by
    funext i; fin_cases i; rfl
  have hw : Fin.removeNth (1 : Fin 2) (![v,w] : Fin 2 → PendulumAngularModel) = ![v] := by
    funext i; fin_cases i; rfl
  rw [hv,hw]
  change (1 : ℤ) • (v.2.2 * w.2.1) + (-1 : ℤ) • (w.2.2 * v.2.1) = _
  simp [sub_eq_add_neg]

theorem angularMeridianPhase_smooth_native (g : Circle) (j : ℝ) :
    ContMDiff JA IP ∞ (angularMeridianPhase g j) := by
  rw [pendulumAngularModel_withCorners,pendulumPhaseModel_withCorners]
  exact angularMeridianPhase_smooth g j

theorem actualAngularMeridian_pullback_liouville (g : Circle) (j : ℝ) :
    Form.pullback (E := PendulumAngularModel) (F := PendulumPhaseModel)
      (angularMeridianPhase g j) nativeSphericalPendulumLiouville =
      Form.pullback (E := PendulumAngularModel) (F := PendulumAngularModel)
        includeAngular (angularModelLiouville j) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let w : Fin 1 → PendulumAngularModel := v
  let D : PendulumAngularModel →L[ℝ] PendulumPhaseModel := mfderiv JA IP (angularMeridianPhase g j) p
  let D' : PendulumAngularModel →L[ℝ] PendulumPhaseModel := mfderiv JT PhaseI (angularMeridianPhase g j) p
  have hD : D = D' := by
    unfold D D'
    rw [pendulumAngularModel_withCorners,pendulumPhaseModel_withCorners]
  have hL : nativePendulumTautological (angularMeridianPhase g j p) (D (w 0)) =
      j * (w 0).1 + p.2.2 * (w 0).2.1 := by
    rw [hD]
    exact actualAngularMeridianPullbackTautological g j p (w 0)
  let A : PendulumAngularModel →L[ℝ] PendulumAngularModel := mfderiv JA JA includeAngular p
  have hA : A = ContinuousLinearMap.id ℝ PendulumAngularModel := includeAngular_mfderiv p
  have hI : (fun i => A (w i)) = ![w 0] := by
    rw [hA]
    funext i
    fin_cases i
    rfl
  change nativePendulumTautological (angularMeridianPhase g j p) (D (w 0)) =
    angularModelLiouville j (includeAngular p) (fun i => A (w i))
  rw [hL,hI]
  exact (angularModelLiouville_apply j (includeAngular p) (w 0)).symm

theorem actualAngularMeridian_pullback_canonical (g : Circle) (j : ℝ)
    (p : PendulumAngularCoordinates) (v w : PendulumAngularModel) :
    Form.eval₂ nativeSphericalPendulumCanonical (angularMeridianPhase g j p)
      (mfderiv JA IP (angularMeridianPhase g j) p v)
      (mfderiv JA IP (angularMeridianPhase g j) p w) =
        v.2.1 * w.2.2 - w.2.1 * v.2.2 := by
  let G := angularMeridianPhase g j
  have hG := exteriorDerivative_pullback_onOpen (angularMeridianPhase g j) isOpen_univ
    (angularMeridianPhase_smooth_native g j).contMDiffOn nativeSphericalPendulumLiouville
    nativeSphericalPendulumLiouville_smooth p (mem_univ p)
  have hA := exteriorDerivative_pullback_onOpen includeAngular isOpen_univ
    includeAngular_smooth.contMDiffOn (angularModelLiouville j)
    (angularModelLiouville_smooth j) p (mem_univ p)
  rw [actualAngularMeridian_pullback_liouville g j] at hG
  rw [hA,includeAngular_mfderiv] at hG
  have h := congrArg (fun f : PendulumAngularModel [⋀^Fin 2]→L[ℝ] ℝ => f ![v,w]) hG
  have hVec : (fun i : Fin 2 => mfderiv JA IP G p ((![v,w] : Fin 2 → PendulumAngularModel) i)) =
      ![mfderiv JA IP G p v,mfderiv JA IP G p w] := by
    funext i; fin_cases i <;> rfl
  change Form.eval₂ (Form.exteriorDerivative (angularModelLiouville j)) (includeAngular p) v w =
      Form.exteriorDerivative nativeSphericalPendulumLiouville (G p)
        (fun i => mfderiv JA IP G p ((![v,w] : Fin 2 → PendulumAngularModel) i)) at h
  rw [hVec,angularModelExterior_eval] at h
  change -(Form.exteriorDerivative nativeSphericalPendulumLiouville (G p)
    ![mfderiv JA IP G p v,mfderiv JA IP G p w]) = _
  rw [← h]
  ring

#print axioms includeAngular_mfderiv
#print axioms angularModelExterior_eval
#print axioms actualAngularMeridian_pullback_liouville
#print axioms actualAngularMeridian_pullback_canonical
end CannasHarness.Smooth.Ch24HW18
