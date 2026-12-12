import CannasHarness.Chapter28NativeParameterLiouville

/-! Literal native exterior derivative of the constructed product
Liouville form. The parameter constant alternating 2-form is computed,
not supplied as a matching witness. No quotient/basicness claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28NativeParameterExterior
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28NativeParameterLiouville
variable {D E G S : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IS" => 𝓘(ℝ,S)
local notation "X" => D×S
local notation "IX" => 𝓘(ℝ,X)
local instance (priority := 100) productCharts : ChartedSpace (D×S) (G×S) :=
  nativeProductChartedSpace (D := D) (G := G) (S := S)
local instance productManifold : IsManifold IX ∞ (G×S) := by
  have h : IsManifold ((ID).prod IS) ∞ (G×S) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod
variable (B : E →L[ℝ] E →L[ℝ] ℝ) (R : S →L[ℝ] E)

/-- Construct the actual parameter-only alternating two-tensor. -/
def nativeParameterAlternatingForm : Form X (G×S) 2 :=
  fun _ ↦ ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (parameterLiouvilleCoefficient B R)).comp (ContinuousLinearMap.snd ℝ D S))

omit [Group G] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Exact alternating evaluation, retaining the sign and 1/2. -/
theorem nativeParameterAlternatingForm_apply (z : G×S) (vs : Fin 2 → X) :
    nativeParameterAlternatingForm B R z vs = (1/2 : ℝ)*
      (B (R (vs 0).2) (R (vs 1).2) - B (R (vs 1).2) (R (vs 0).2)) := by
  let A := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let L : X →L[ℝ] (X [⋀^Fin 1]→L[ℝ] ℝ) :=
    (A.comp (parameterLiouvilleCoefficient B R)).comp (ContinuousLinearMap.snd ℝ D S)
  have hCalc : ContinuousAlternatingMap.alternatizeUncurryFin L vs = (1/2 : ℝ)*
      (B (R (vs 0).2) (R (vs 1).2) - B (R (vs 1).2) (R (vs 0).2)) := by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
    have hL (x : X) (v : Fin 1 → X) : L x v = (1/2 : ℝ)*B (R x.2) (R (v 0).2) := rfl
    rw [hL,hL]
    simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
    change (1/2 : ℝ)*B (R (vs 0).2) (R (vs 1).2) +
      -((1/2 : ℝ)*B (R (vs 1).2) (R (vs 0).2)) = _
    ring
  exact hCalc

/-- The actual native group-product chart leaves the parameter jet
unchanged. This equation is proved from the genuine chart and native
projection, not assumed as a trivialization. -/
theorem nativeProductChart_parameter_jet (z : G×S) :
    (ContinuousLinearMap.snd ℝ D S).comp
      (mfderiv IX IX (chartAt X z) z) = ContinuousLinearMap.snd ℝ D S := by
  let c := chartAt X z
  have hc : MDifferentiableAt IX IX c z :=
    ((contMDiffOn_chart (I := IX) (n := ∞) z (mem_chart_source X z)).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source X z))).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt IX IS (Prod.snd : X → S) (c z) :=
    (ContinuousLinearMap.snd ℝ D S).differentiableAt.mdifferentiableAt
  have hChain := mfderiv_comp z hs hc
  have hEq : (Prod.snd : X → S) ∘ c = (Prod.snd : G×S → S) := by
    funext q
    change chartAt S z.2 q.2 = q.2
    rw [chartAt_self_eq]
    rfl
  have hNorm : (mfderiv IX IS (Prod.snd : X → S) (c z) : X →L[ℝ] S) =
      ContinuousLinearMap.snd ℝ D S := by
    change (mfderiv IX IS (ContinuousLinearMap.snd ℝ D S) (c z) : X →L[ℝ] S) = _
    rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  have hNative : (mfderiv IX IS (Prod.snd : G×S → S) z : X →L[ℝ] S) =
      ContinuousLinearMap.snd ℝ D S := by
    convert! (mfderiv_snd (I := ID) (I' := IS) (x := z)) using 1
  rw [hEq,hNorm,hNative] at hChain
  exact hChain.symm

/-- True coordinate exterior calculation of the constructed one-form. -/
theorem nativeParameterLiouville_exterior_chart (z₀ : G×S) (y : X)
    (hy : y ∈ (chartAt X z₀).target) :
    extDerivWithin (Form.inChart (nativeParameterLiouville B R) z₀) (chartAt X z₀).target y =
      nativeParameterAlternatingForm B R z₀ := by
  have hEq : EqOn (Form.inChart (nativeParameterLiouville B R) z₀)
      (fun x : X ↦ ContinuousAlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1)
        (parameterLiouvilleCoefficient B R x.2)) (chartAt X z₀).target :=
    fun x hx ↦ nativeParameterLiouville_chart B R z₀ x hx
  rw [extDerivWithin_congr' hEq hy]
  let A := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let L : X →L[ℝ] (X [⋀^Fin 1]→L[ℝ] ℝ) :=
    (A.comp (parameterLiouvilleCoefficient B R)).comp (ContinuousLinearMap.snd ℝ D S)
  have hFun : (fun x : X ↦ ContinuousAlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1)
      (parameterLiouvilleCoefficient B R x.2)) = L := rfl
  rw [hFun]
  unfold extDerivWithin
  rw [fderivWithin_of_mem_nhds ((chartAt X z₀).open_target.mem_nhds hy),ContinuousLinearMap.fderiv]
  rfl

/-- Genuine native dκ equals the actually constructed constant slice
2-form; all chart/source derivative identifications are internal. -/
theorem nativeParameterLiouville_exterior :
    Form.exteriorDerivative (nativeParameterLiouville (D := D) (G := G) B R) =
      nativeParameterAlternatingForm B R := by
  funext z
  have hE := nativeParameterLiouville_exterior_chart B R z (chartAt X z z)
    ((chartAt X z).map_source (mem_chart_source X z))
  change (extDerivWithin (Form.inChart (nativeParameterLiouville B R) z)
    (chartAt X z).target (chartAt X z z)).compContinuousLinearMap (mfderiv IX IX (chartAt X z) z) = _
  rw [hE]
  apply ContinuousAlternatingMap.ext
  intro vs
  change nativeParameterAlternatingForm B R z (fun j ↦ mfderiv IX IX (chartAt X z) z (vs j)) =
    nativeParameterAlternatingForm B R z vs
  rw [nativeParameterAlternatingForm_apply,nativeParameterAlternatingForm_apply]
  have h0 := congrArg (fun L : X →L[ℝ] S ↦ L (vs 0)) (nativeProductChart_parameter_jet z)
  have h1 := congrArg (fun L : X →L[ℝ] S ↦ L (vs 1)) (nativeProductChart_parameter_jet z)
  change (mfderiv IX IX (chartAt X z) z (vs 0)).2 = (vs 0).2 at h0
  change (mfderiv IX IX (chartAt X z) z (vs 1)).2 = (vs 1).2 at h1
  rw [h0,h1]

end CannasHarness.Chapter28NativeParameterExterior
