import CannasHarness.Chapter16ConstantLevi

/-! The actual integrable local charts, not a supplied (1,1) identity,
force the native potential form to be J-invariant. The chart and its inverse
need be smooth only on their actual open source/target, exactly as printed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch16IntegrablePotentialInvariant
open Ch16ConstantLevi Ch16PotentialNaturality Ch16LocalExteriorCalculus
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The genuine complex-coordinate proof, for an arbitrary integrable J. -/
theorem potentialForm_invariant (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (ρ : M → ℝ) (hρ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ρ) :
    IsRealElevenForm J (potentialForm J ρ) := by
  intro p u v
  obtain ⟨n,e,hp,he,hei,hcomm⟩ := hJ p
  let C := EuclideanSpace ℂ (Fin n)
  let A : C →L[ℝ] C := (Complex.I • ContinuousLinearMap.id ℂ C).restrictScalars ℝ
  have hA (w : C) : A (A w) = -w := by
    change Complex.I • (Complex.I • w) = -w
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  let K := constantJ A hA
  let f : C → ℝ := ρ ∘ e.symm
  let α := dComplex J ρ
  let x := e p
  have hx : x ∈ e.target := e.map_source hp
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
      eventuallyEq_of_mem (e.open_target.mem_nhds hz) (fun w hw => e.right_inv hw)
    have hd := hEq.mfderiv_eq (I := 𝓘(ℝ,C)) (I' := 𝓘(ℝ,C))
    rw [mfderiv_comp z ((heAt (e.symm z) (e.map_target hz)).mdifferentiableAt (by simp))
      ((heiAt z hz).mdifferentiableAt (by simp)),mfderiv_id] at hd
    exact hd
  have hInvComm (z : C) (hz : z ∈ e.target) (w : C) :
      mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm z (A w) =
        J.endomorphism (e.symm z) (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm z w) := by
    let S : C →L[ℝ] E := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm z
    let D : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) e (e.symm z)
    have hRight (w : C) : D (S w) = w := DFunLike.congr_fun (hDS z hz) w
    have hLeft (w : E) : S (D w) = w := by
      have h := hSD (e.symm z) (e.map_target hz)
      rw [e.right_inv hz] at h
      exact DFunLike.congr_fun h w
    have hc := hcomm (e.symm z) (e.map_target hz) (S w)
    change D (J.endomorphism (e.symm z) (S w)) = A (D (S w)) at hc
    rw [hRight] at hc
    calc
      S (A w) = S (D (J.endomorphism (e.symm z) (S w))) := congrArg S hc.symm
      _ = J.endomorphism (e.symm z) (S w) := hLeft _
  have hPrimitive : EqOn
      (show C → C [⋀^Fin 1]→L[ℝ] ℝ from dComplex K f)
      (show C → C [⋀^Fin 1]→L[ℝ] ℝ from Form.pullback (E := C) (F := E) e.symm α)
      e.target := by
    intro z hz
    have hd := mfderiv_comp z (hρ.mdifferentiableAt (by simp))
      ((heiAt z hz).mdifferentiableAt (by simp))
    ext w
    change -(mfderiv 𝓘(ℝ,C) 𝓘(ℝ,ℝ) f z) (A (w 0)) =
      -(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ρ (e.symm z))
        (J.endomorphism (e.symm z) (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm z (w 0)))
    rw [hd]
    exact congrArg (fun w => -(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ρ (e.symm z)) w) (hInvComm z hz (w 0))
  have hf : ContDiffAt ℝ ∞ f x := (hρ.contMDiffAt.comp x (heiAt x hx)).contDiffAt
  have hNat := exteriorDerivative_pullback_onOpen e.symm e.open_target hei α
    (dComplex_isSmooth J ρ hρ) x hx
  rw [exteriorDerivative_model] at hNat
  have hEqD := (eventuallyEq_of_mem (e.open_target.mem_nhds hx)
    (fun z hz => hPrimitive hz)).extDeriv_eq
  have hAt : e.symm x = p := e.left_inv hp
  rw [hAt] at hNat
  let D : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) e p
  let S : C →L[ℝ] E := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm x
  have hPot : potentialForm K f x = (potentialForm J ρ p).compContinuousLinearMap S := by
    unfold potentialForm
    change (1/4 : ℝ) • Form.exteriorDerivative (dComplex K f) x = _
    rw [exteriorDerivative_model,hEqD,hNat]
    ext w
    rfl
  have hLeft (w : E) : S (D w) = w := DFunLike.congr_fun (hSD p hp) w
  have hVal (a b : TangentSpace 𝓘(ℝ,E) p) :
      Form.eval₂ (potentialForm K f) x (D a) (D b) =
        Form.eval₂ (potentialForm J ρ) p a b := by
    unfold Form.eval₂
    rw [hPot]
    apply congrArg (potentialForm J ρ p)
    funext j
    fin_cases j <;> exact hLeft _
  calc
    Form.eval₂ (potentialForm J ρ) p (J.endomorphism p u) (J.endomorphism p v) =
        Form.eval₂ (potentialForm K f) x (D (J.endomorphism p u)) (D (J.endomorphism p v)) :=
      (hVal _ _).symm
    _ = Form.eval₂ (potentialForm K f) x (A (D u)) (A (D v)) := by
      rw [hcomm p hp u,hcomm p hp v]
      rfl
    _ = Form.eval₂ (potentialForm K f) x (D u) (D v) := potential_invariant A hA f x hf _ _
    _ = Form.eval₂ (potentialForm J ρ) p u v := hVal _ _

#print axioms potentialForm_invariant
end CannasHarness.Smooth.Ch16IntegrablePotentialInvariant
