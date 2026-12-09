import CannasHarness.CodexAIGCChapter30TrivialCircle
import CannasHarness.CodexAIGCChapter29SphereCollapse

/-! §30.1 PDF199:b004,b005,b009: every supplied genuine round-sphere
Liouville carrier has positive total mass. No existence is asserted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory Topology Filter
open scoped Matrix ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum
local notation "V" => RealCoordinates 2

private def e (i : Fin 2) : V := EuclideanSpace.single i 1

private theorem chartInverse_isInvertible (p : Sphere) (y : V)
    (hy : y ∈ (chartAt V p).target) :
    (mfderiv (𝓡 2) (𝓡 2) (chartAt V p).symm y).IsInvertible := by
  let c := extChartAt (𝓡 2) p
  have hc : y ∈ c.target := by
    rw [show c.target = (𝓡 2).symm ⁻¹' (chartAt V p).target ∩ range (𝓡 2) from extChartAt_target _ _]
    exact ⟨hy,mem_range_self y⟩
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 2) hc
  rw [show ((extChartAt (𝓡 2) p).symm : V → Sphere) = (chartAt V p).symm by rfl,
    show range (𝓡 2) = (univ : Set V) by simp,mfderivWithin_univ] at h
  exact h

private theorem finTwo_offDiag_ne_zero (A : V [⋀^Fin 2]→L[ℝ] ℝ)
    (hnd : ∀ u : V, (∀ v : V, A ![u,v] = 0) → u = 0) :
    A ![e 0,e 1] ≠ 0 := by
  intro hz
  let L : V →ₗ[ℝ] ℝ := A.toAlternatingMap.toMultilinearMap.toLinearMap ![e 0,e 0] 1
  have hL (x : V) : L x = A ![e 0,x] := by
    change A (Function.update ![e 0,e 0] (1:Fin 2) x) = _
    congr 1
    funext i
    fin_cases i <;> simp
  have h0 : L (e 0) = 0 := by
    rw [hL]
    exact A.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have h1 : L (e 1) = 0 := (hL _).trans hz
  have hx (x : V) : L x = 0 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have he0 : b 0 = e 0 := EuclideanSpace.basisFun_apply (Fin 2) ℝ 0
    have he1 : b 1 = e 1 := EuclideanSpace.basisFun_apply (Fin 2) ℝ 1
    rw [← b.sum_repr x,map_sum,Fin.sum_univ_two,map_smul,map_smul,he0,he1,h0,h1]
    simp
  have he := hnd (e 0) (fun v => (hL v).symm.trans (hx v))
  have he' := congrArg (fun x : V => x 0) he
  simp [e] at he'

private theorem sphere_chart_offDiag (p : Sphere) (y : V) (hy : y ∈ (chartAt V p).target) :
    Form.inChart sphereRoundSymplectic.form p y ![e 0,e 1] ≠ 0 := by
  let c := chartAt V p
  let D : V →L[ℝ] V := mfderiv (𝓡 2) (𝓡 2) c.symm y
  have hd : D.IsInvertible := chartInverse_isInvertible p y hy
  apply finTwo_offDiag_ne_zero
  intro u hu
  have hu0 : D u = 0 := by
    apply sphereRoundSymplectic.isSymplectic.2.2 (c.symm y)
    intro v
    obtain ⟨w,rfl⟩ := hd.surjective v
    have he : D ∘ ![u,w] = ![D u,D w] := by
      funext i
      fin_cases i <;> rfl
    change (sphereRoundSymplectic.form (c.symm y)) ![D u,D w] = 0
    have h := congrArg (fun zz : Fin 2 → V => (sphereRoundSymplectic.form (c.symm y)) zz) he
    exact h.symm.trans (hu w)
  exact hd.injective (hu0.trans D.map_zero.symm)

private theorem sphere_density_abs (p : Sphere) (y : V) :
    liouvilleDensity (n := 1) sphereRoundSymplectic p y =
      |Form.inChart sphereRoundSymplectic.form p y ![e 0,e 1]| := by
  let A := Form.inChart sphereRoundSymplectic.form p y
  have h0 := A.map_eq_zero_of_eq ![e 0,e 0] (i := 0) (j := 1) rfl (by decide)
  have h1 := A.map_eq_zero_of_eq ![e 1,e 1] (i := 0) (j := 1) rfl (by decide)
  have hs := A.toAlternatingMap.map_swap (v := ![e 0,e 1]) (i := (0:Fin 2)) (j := 1) (by decide)
  have hs' : A ![e 1,e 0] = -A ![e 0,e 1] := by
    have he : ![e 0,e 1] ∘ Equiv.swap (0:Fin 2) 1 = ![e 1,e 0] := by
      funext i
      fin_cases i <;> simp
    rw [he] at hs
    exact hs
  change Real.sqrt (Matrix.det (fun i j => A ![e i,e j] : Matrix (Fin 2) (Fin 2) ℝ)) = _
  rw [Matrix.det_fin_two]
  change Real.sqrt (A ![e 0,e 0] * A ![e 1,e 1] - A ![e 0,e 1] * A ![e 1,e 0]) = _
  rw [h0,h1,hs']
  rw [show (0:ℝ)*0-A ![e 0,e 1]*(-A ![e 0,e 1]) = (A ![e 0,e 1])^2 by ring,
    Real.sqrt_sq_eq_abs]

theorem roundSphereLiouville_total_ne_zero (η : RoundSphereLiouville) :
    η.measure univ ≠ 0 := by
  let p := heightMeridian ⟨0,by norm_num⟩
  let c := chartAt V p
  let y := c p
  have hy : y ∈ c.target := c.map_source (mem_chart_source _ _)
  let f : V → ℝ := fun x => |Form.inChart sphereRoundSymplectic.form p x ![e 0,e 1]|
  have hp : 0 < f y := abs_pos.mpr (sphere_chart_offDiag p y hy)
  have hC : ContinuousOn f c.target := by
    have hf := (sphereRoundSymplectic.isSymplectic.1 p).continuousOn
    exact (((ContinuousAlternatingMap.apply ℝ V ℝ (![e 0,e 1] : Fin 2 → V)).continuous).comp_continuousOn hf).abs
  let t := f y / 2
  have ht : 0 < t := half_pos hp
  have hV := (hC y hy).continuousAt (c.open_target.mem_nhds hy)
  have hn : {x | t < f x} ∈ nhds y := hV.eventually (eventually_gt_nhds (show t < f y from half_lt_self hp))
  obtain ⟨U,hU,hopen,hyU⟩ := mem_nhds_iff.mp (inter_mem (c.open_target.mem_nhds hy) hn)
  have hvol : 0 < (volume : Measure V) U := hopen.measure_pos _ ⟨y,hyU⟩
  have hle : ∀ᵐ x ∂(volume : Measure V).restrict U,
      ENNReal.ofReal t ≤ ENNReal.ofReal (liouvilleDensity (n := 1) sphereRoundSymplectic p x) := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    rw [sphere_density_abs]
    exact ENNReal.ofReal_le_ofReal (hU hx).2.le
  have hI := lintegral_mono_ae hle
  rw [setLIntegral_const] at hI
  have hpI : 0 < ∫⁻ x in U, ENNReal.ofReal (liouvilleDensity (n := 1) sphereRoundSymplectic p x) ∂volume :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ht).ne' hvol.ne').trans_le hI
  have he := η.local_density p U hopen.measurableSet (fun _ hx => (hU hx).1)
  rw [← he] at hpI
  exact (hpI.trans_le (measure_mono (subset_univ _))).ne'

theorem not_printed_DH_for_any_roundSphereLiouville (η : RoundSphereLiouville) :
    ¬ duistermaatHeckmanPolynomialStatement (n := 1) (m := 1) sphereTrivialCircleAction
      sphereRoundSymplectic η sphereTrivialMoment :=
  not_printed_DH_for_trivial_roundSphere η (roundSphereLiouville_total_ne_zero η)

#print axioms roundSphereLiouville_total_ne_zero
#print axioms not_printed_DH_for_any_roundSphereLiouville
end CannasHarness.Smooth.Ch21SphereRotation
