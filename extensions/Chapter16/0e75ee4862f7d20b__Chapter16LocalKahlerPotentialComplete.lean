import CannasHarness.Chapter16OpenPotentialTransport

/-! Exact original Cannas Theorem16.5 on its native manifold statement.
The actual integrable chart, variable model potential, all smooth/closed/
invariance transports and inverse derivative identities are constructed. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch16LocalKahlerPotentialComplete
open Ch16NativeDbarDictionary Ch16RealPotentialNormalization Ch16ConstantLevi
open Ch16VariableModelPotential Ch16LocalTwoFormTransport Ch16OpenPotentialTransport
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Full original native local real(1,1) potential statement, with the
exact historical1/4 convention and no chart-potential or analytic solver premise. -/
theorem theorem16_5 (J : AlmostComplexStructure E M) (w : Form E M 2) :
    localKahlerPotentialStatement J w := by
  intro hJ hw hc hInv p
  obtain ⟨n,e,hp,he,hei,hcomm⟩ := hJ p
  let C := EuclideanSpace ℂ (Fin n)
  let K := constantJ (E := C) standardJ standardJ_square
  have heAt (q : M) (hq : q ∈ e.source) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,C) ∞ e q :=
    (he q hq).contMDiffAt (e.open_source.mem_nhds hq)
  have heiAt (z : C) (hz : z ∈ e.target) : ContMDiffAt 𝓘(ℝ,C) 𝓘(ℝ,E) ∞ e.symm z :=
    (hei z hz).contMDiffAt (e.open_target.mem_nhds hz)
  have hSD (q : M) (hq : q ∈ e.source) :
      (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm (e q)).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) e q) = ContinuousLinearMap.id ℝ E := by
    have hEq : (e.symm ∘ e) =ᶠ[𝓝 q] (id : M → M) :=
      eventuallyEq_of_mem (e.open_source.mem_nhds hq) (fun z hz => e.left_inv hz)
    have hd := hEq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
    rw [mfderiv_comp q ((heiAt (e q) (e.map_source hq)).mdifferentiableAt (by simp))
      ((heAt q hq).mdifferentiableAt (by simp)),mfderiv_id] at hd
    exact hd
  have hDS (z : C) (hz : z ∈ e.target) :
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) e (e.symm z)).comp
        (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm z) = ContinuousLinearMap.id ℝ C := by
    have hEq : (e ∘ e.symm) =ᶠ[𝓝 z] (id : C → C) :=
      eventuallyEq_of_mem (e.open_target.mem_nhds hz) (fun y hy => e.right_inv hy)
    have hd := hEq.mfderiv_eq (I := 𝓘(ℝ,C)) (I' := 𝓘(ℝ,C))
    rw [mfderiv_comp z ((heAt (e.symm z) (e.map_target hz)).mdifferentiableAt (by simp))
      ((heiAt z hz).mdifferentiableAt (by simp)),mfderiv_id] at hd
    exact hd
  have hInverseComm (z : C) (hz : z ∈ e.target) (v : C) :
      mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm z (standardJ (E := C) v) =
        J.endomorphism (e.symm z) (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm z v) := by
    let S : C →L[ℝ] E := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm z
    let D : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) e (e.symm z)
    have hRight (v : C) : D (S v) = v := DFunLike.congr_fun (hDS z hz) v
    have hLeft (v : E) : S (D v) = v := by
      have h := hSD (e.symm z) (e.map_target hz)
      rw [e.right_inv hz] at h
      exact DFunLike.congr_fun h v
    have h := hcomm (e.symm z) (e.map_target hz) (S v)
    change D (J.endomorphism (e.symm z) (S v)) = standardJ (E := C) (D (S v)) at h
    rw [hRight] at h
    calc
      S (standardJ (E := C) v) = S (D (J.endomorphism (e.symm z) (S v))) := congrArg S h.symm
      _ = J.endomorphism (e.symm z) (S v) := hLeft _
  let W : C → C [⋀^Fin 2]→L[ℝ] ℝ := Form.pullback (E := C) (F := E) e.symm w
  have hWSmooth : ContDiffOn ℝ ∞ W e.target := pullback_twoForm_smoothOn e.symm e.open_target hei w hw
  have hWClosed (z : C) (hz : z ∈ e.target) : extDeriv W z = 0 :=
    pullback_closed_onOpen e.symm e.open_target hei w hw hc z hz
  have hWInv (z : C) (hz : z ∈ e.target) (v u : C) :
      W z ![standardJ (E := C) v,standardJ (E := C) u] = W z ![v,u] := by
    let S : C →L[ℝ] E := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm z
    have hv : S (standardJ (E := C) v) = J.endomorphism (e.symm z) (S v) := hInverseComm z hz v
    have hu : S (standardJ (E := C) u) = J.endomorphism (e.symm z) (S u) := hInverseComm z hz u
    have hvec : (S ∘ ![standardJ (E := C) v,standardJ (E := C) u]) =
        ![J.endomorphism (e.symm z) (S v),J.endomorphism (e.symm z) (S u)] := by
      funext j; fin_cases j
      · exact hv
      · exact hu
    have hvec0 : (S ∘ ![v,u]) = ![S v,S u] := by funext j; fin_cases j <;> rfl
    change ((w (e.symm z)).compContinuousLinearMap S) ![standardJ (E := C) v,standardJ (E := C) u] =
      ((w (e.symm z)).compContinuousLinearMap S) ![v,u]
    change (w (e.symm z)) (S ∘ ![standardJ (E := C) v,standardJ (E := C) u]) =
      (w (e.symm z)) (S ∘ ![v,u])
    have h1 := congrArg (fun ts : Fin 2 → E => w (e.symm z) ts) hvec
    have h0 := congrArg (fun ts : Fin 2 → E => w (e.symm z) ts) hvec0
    exact h1.trans ((hInv (e.symm z) (S v) (S u)).trans h0.symm)
  obtain ⟨r,hr,hrTarget,rho,hrho,hWPotential⟩ := exists_ball_variable_model_potential W e.open_target
    hWSmooth hWClosed hWInv (e p) (e.map_source hp)
  let U := e.source ∩ e ⁻¹' ball (e p) r
  have hU : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  have hpU : p ∈ U := ⟨hp,mem_ball_self hr⟩
  refine ⟨U,hU,hpU,rho ∘ e,?_,?_⟩
  · intro q hq
    exact (hrho.contMDiff.contMDiffAt.comp q (heAt q hq.1)).contMDiffWithinAt
  · intro q hq
    have hComm (y : M) (hy : y ∈ e.source) (v : TangentSpace 𝓘(ℝ,E) y) :
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) e y (J.endomorphism y v) =
          standardJ (E := C) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) e y v) := hcomm y hy v
    have hNat := potentialForm_pullback_onOpen J e e.open_source he hComm rho hrho q hq.1
    rw [hNat]
    change w q = (potentialForm K rho (e q)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) e q)
    rw [← hWPotential (e q) hq.2]
    let D : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) e q
    let S : C →L[ℝ] E := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm (e q)
    have hLeft (v : E) : S (D v) = v := DFunLike.congr_fun (hSD q hq.1) v
    ext vs
    change w q vs = ((w (e.symm (e q))).compContinuousLinearMap S).compContinuousLinearMap D vs
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hpoint : e.symm (e q) = q := e.left_inv hq.1
    have hvec : (S ∘ D ∘ vs) = vs := by funext j; exact hLeft (vs j)
    exact (congrArg₂ (fun pt : M => fun ts : Fin 2 → E => w pt ts) hpoint hvec).symm

#print axioms theorem16_5
end CannasHarness.Smooth.Ch16LocalKahlerPotentialComplete
