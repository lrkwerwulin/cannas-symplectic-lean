import CannasHarness.Chapter28NativeProductCoframePotential
import CannasHarness.Chapter16LocalExteriorCalculus

/-! Genuine native Liouville potential and its constant exterior
2-form on the parameter factor of ORIGINAL G × S. All product chart
and derivative identities are proved; no form or matching witness is
supplied. This is calculus support, not an associated model theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28NativeParameterLiouville
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeProductCoframePotential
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

/-- Actual continuous-linear parameter-to-covector coefficient. -/
def parameterLiouvilleCoefficient : S →L[ℝ] (X →L[ℝ] ℝ) :=
  (1/2 : ℝ) • ((ContinuousLinearMap.compL ℝ X E ℝ).flip
    (R.comp (ContinuousLinearMap.snd ℝ D S))).comp (B.comp R)

/-- Actual native one-form κ_(g,s)(xi,u)=1/2 B(Rs,Ru). -/
def nativeParameterLiouville : Form X (G×S) 1 :=
  fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1)
    (parameterLiouvilleCoefficient B R z.2)

omit [Group G] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Literal evaluation on the true native product tangent. -/
theorem nativeParameterLiouville_apply (z : G×S) (u : X) :
    nativeParameterLiouville B R z ![u] = (1/2 : ℝ)*B (R z.2) (R u.2) := rfl

/-- Exact native inverse-chart coefficients, with no group-chart
jet assumed. Only the genuine parameter projection survives. -/
theorem nativeParameterLiouville_chart (z₀ : G×S) (y : X)
    (hy : y ∈ (chartAt X z₀).target) :
    Form.inChart (nativeParameterLiouville B R) z₀ y =
      ContinuousAlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1)
        (parameterLiouvilleCoefficient B R y.2) := by
  let c := chartAt X z₀
  have hc : MDifferentiableAt IX IX c.symm y :=
    ((contMDiffOn_chart_symm (I := IX) (n := ∞) y hy).contMDiffAt
      (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hSnd : MDifferentiableAt IX IS (Prod.snd : G×S → S) (c.symm y) := by
    convert! (contMDiff_snd : ContMDiff ((ID).prod IS) IS ∞ (Prod.snd : G×S → S)).mdifferentiableAt (by simp) using 1
    exact modelWithCornersSelf_prod
  have hComp := mfderiv_comp y hSnd hc
  have hEq : (Prod.snd : G×S → S) ∘ c.symm = (Prod.snd : X → S) := by
    funext x
    change (chartAt S z₀.2).symm x.2 = x.2
    rw [chartAt_self_eq]
    rfl
  have hLeft : (mfderiv IX IS ((Prod.snd : G×S → S) ∘ c.symm) y : X →L[ℝ] S) =
      ContinuousLinearMap.snd ℝ D S := by
    rw [hEq]
    change (mfderiv IX IS (ContinuousLinearMap.snd ℝ D S) y : X →L[ℝ] S) = _
    rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  rw [hLeft] at hComp
  have hSndJet : (mfderiv IX IS (Prod.snd : G×S → S) (c.symm y) : X →L[ℝ] S) =
      ContinuousLinearMap.snd ℝ D S := by
    convert! (mfderiv_snd (I := ID) (I' := IS) (x := c.symm y)) using 1
  rw [hSndJet] at hComp
  apply ContinuousAlternatingMap.ext
  intro vs
  change (1/2 : ℝ)*B (R (c.symm y).2) (R ((mfderiv IX IX c.symm y (vs 0)).2)) =
    (1/2 : ℝ)*B (R y.2) (R (vs 0).2)
  have hPt : (c.symm y).2 = y.2 := congrFun hEq y
  have hVec := congrArg (fun L : X →L[ℝ] S ↦ L (vs 0)) hComp
  change (vs 0).2 = (mfderiv IX IX c.symm y (vs 0)).2 at hVec
  rw [hPt,← hVec]

/-- Genuine smoothness on every actual native chart. -/
theorem nativeParameterLiouville_smooth : Form.IsSmooth (nativeParameterLiouville (D := D) (G := G) B R) := by
  intro z₀
  let A := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  let L : X →L[ℝ] (X →L[ℝ] ℝ) := (parameterLiouvilleCoefficient B R).comp (ContinuousLinearMap.snd ℝ D S)
  have hL : ContDiff ℝ ∞ L := by
    convert! ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X) (F := X →L[ℝ] ℝ) (n := ∞) L using 1
  have hSmooth : ContDiff ℝ ∞ (fun y : X ↦ A (parameterLiouvilleCoefficient B R y.2)) := by
    have hEq : (fun y : X ↦ A (parameterLiouvilleCoefficient B R y.2)) = A ∘ L := rfl
    rw [hEq]
    exact A.contDiff.comp hL
  apply hSmooth.contDiffOn.congr
  intro y hy
  exact nativeParameterLiouville_chart B R z₀ y hy

end CannasHarness.Chapter28NativeParameterLiouville
