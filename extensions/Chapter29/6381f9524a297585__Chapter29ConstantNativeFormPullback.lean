import CannasHarness.Chapter06AlternatingPullbackSmooth
import CannasHarness.Chapter16LocalExteriorCalculus

/-! Narrow native constant-form pullback calculus on the actual atlas.
Closedness is proved by the exact checked exterior naturality supplier,
not supplied as a condition on the pulled-back form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ConstantNativeFormPullback
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06AlternatingPullbackSmooth
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {k : ℕ}

/-- The actual constant native model form is smooth in its stock atlas. -/
theorem constant_form_smooth (A : F[⋀^Fin k]→L[ℝ]ℝ) : Form.IsSmooth (fun _ : F↦A) := by
  intro p
  rw [inChart_model]
  exact contDiffOn_const

/-- True chartwise closedness of the native constant model form. -/
theorem constant_form_closed (A : F[⋀^Fin k]→L[ℝ]ℝ) : Form.IsClosed (fun _ : F↦A) := by
  intro p y _hy
  rw [inChart_model]
  unfold extDerivWithin
  rw [fderivWithin_const_apply,←ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  exact map_zero _

/-- Genuine native smoothness of the pullback of an actual constant
alternating form by a true smooth map into its ORIGINAL normed model. -/
theorem constant_form_pullback_smooth [FiniteDimensional ℝ E]
    (j : M→F) (hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ j) (A : F[⋀^Fin k]→L[ℝ]ℝ) :
    Form.IsSmooth (Form.pullback (E := E) j (fun _ : F↦A)) := by
  intro p
  let c := chartAt E p
  let f : E→F := j∘c.symm
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hf : ContDiffOn ℝ ∞ f c.target := (hj.comp_contMDiffOn hc).contDiffOn
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) c.target := by
    have h := hf.fderivWithin c.open_target.uniqueDiffOn (by rw [ENat.coe_top_add_one])
    exact h.congr (fun x hx↦(fderivWithin_of_mem_nhds (c.open_target.mem_nhds hx)).symm)
  have hS := tensor_pullback_smoothOn k (fun _ : E↦A) (fderiv ℝ f) contDiffOn_const hDf
  apply hS.congr
  intro x hx
  have hC := (hc x hx).contMDiffAt (c.open_target.mem_nhds hx)
  have hd := mfderiv_comp x (hj.mdifferentiableAt (x := c.symm x) (by simp)) (hC.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  apply ContinuousAlternatingMap.ext
  intro vs
  change A (fun i↦(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) j (c.symm x))
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm x) (vs i)))=
    A (fun i↦fderiv ℝ f x (vs i))
  exact congrArg A (funext (fun i↦(congrArg (fun L : E→L[ℝ]F↦L (vs i)) hd).symm))

/-- Actual exterior derivative vanishes at every point of a genuine
open smooth-map window. No smooth extension outside it is assumed. -/
theorem constant_pullback_exterior_zero_on (j : M→F) {U : Set M} (hU : IsOpen U)
    (hj : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ j U) (A : F[⋀^Fin k]→L[ℝ]ℝ)
    (p : M) (hp : p∈U) :
    Form.exteriorDerivative (Form.pullback (E := E) j (fun _ : F↦A)) p=0 := by
  rw [exteriorDerivative_pullback_onOpen j hU hj _ (constant_form_smooth A) p hp]
  have hZero : Form.exteriorDerivative (fun _ : F↦A) (j p)=0 := by
    dsimp only [Form.exteriorDerivative]
    rw [constant_form_closed A (j p) (chartAt F (j p) (j p))
      ((chartAt F (j p)).map_source (mem_chart_source F (j p)))]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  rw [hZero]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

/-- Native exterior zero plus true native smoothness gives the exact
canonical ALL-chart IsClosed predicate, not merely one base-chart test. -/
theorem closed_of_exterior_zero (A : Form E M k) (hA : Form.IsSmooth A)
    (hZero : ∀p,Form.exteriorDerivative A p=0) : Form.IsClosed A := by
  have hE : Form.exteriorDerivative A=0 := funext hZero
  intro p y hy
  rw [←exteriorDerivative_inChart A hA p y hy,hE]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

/-- True all-chart closedness from genuine local pullbacks of a fixed
constant native ambient form. The local maps need only be smooth on
those actual open neighborhoods, with no global extension hypothesis. -/
theorem closed_of_locally_constant_pullbacks (B : Form E M k) (hB : Form.IsSmooth B)
    (A : F[⋀^Fin k]→L[ℝ]ℝ)
    (hLoc : ∀p : M,∃U : Set M,IsOpen U∧p∈U∧∃j : M→F,
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ j U∧
      ∀x∈U,B x=(Form.pullback (E := E) j (fun _ : F↦A)) x) : Form.IsClosed B := by
  apply closed_of_exterior_zero B hB
  intro p
  obtain ⟨U,hU,hp,j,hj,hEq⟩ := hLoc p
  let c := chartAt E p
  have hpC : p∈c.source := mem_chart_source E p
  have hy : c p∈c.target := c.map_source hpC
  have hC : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm (c p) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (c p) hy).contMDiffAt (c.open_target.mem_nhds hy)
  have hpU : c.symm (c p)∈U := by
    rw [c.left_inv hpC]
    exact hp
  have hNear : Form.inChart B p=ᶠ[𝓝 (c p)]
      Form.inChart (Form.pullback (E := E) j (fun _ : F↦A)) p := by
    filter_upwards [hC.continuousAt.eventually_mem (hU.mem_nhds hpU)] with y hyU
    exact congrArg (fun T : E[⋀^Fin k]→L[ℝ]ℝ↦
      T.compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm y)) (hEq (c.symm y) hyU)
  have hExt : extDerivWithin (Form.inChart B p) c.target (c p)=
      extDerivWithin (Form.inChart (Form.pullback (E := E) j (fun _ : F↦A)) p) c.target (c p) := by
    unfold extDerivWithin
    simp only [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
    exact hNear.extDeriv_eq
  have hSame : Form.exteriorDerivative B p=
      Form.exteriorDerivative (Form.pullback (E := E) j (fun _ : F↦A)) p := by
    exact congrArg (fun T : E[⋀^Fin (k+1)]→L[ℝ]ℝ↦
      T.compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p : E→L[ℝ]E)) hExt
  rw [hSame]
  exact constant_pullback_exterior_zero_on j hU hj A p hp

end CannasHarness.Chapter29ConstantNativeFormPullback
