import CannasHarness.Chapter11ActualPositiveSphereRadialGraph
import CannasHarness.Chapter10GrayNativeContactCoordinates
import CannasHarness.Chapter16LocalExteriorCalculus
import CannasHarness.Chapter30NativeCouplingContraction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact Liouville form on the native compact radial graph. It pulls
back to the arbitrary positive conformal multiple of the original
sphere contact potential: the radial term vanishes by alternation.
The graph is not assumed to be a contact-type embedding. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Metric Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ActualRadialLiouville
open Ch11ActualPositiveSphereRadialGraph Ch10GrayNativeContactCoordinates
open Ch16LocalExteriorCalculus Ch30ActualCircleCoupling
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "IH" => 𝓘(ℝ,H)
local notation "A₁" => (H [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (H [⋀^Fin 2]→L[ℝ]ℝ)

def actualWeinsteinLiouvilleCLM (Ω : A₂) : H→L[ℝ]A₁ := (1/2:ℝ) • Ω.curryLeft

def actualWeinsteinLiouville (Ω : A₂) : Form H H 1 := fun p=>actualWeinsteinLiouvilleCLM Ω p

theorem actual_weinstein_liouville_eval (Ω : A₂) (x v : H) :
    Form.eval₁ (actualWeinsteinLiouville Ω) x v=(1/2:ℝ)*Ω ![x,v] := rfl

theorem actual_weinstein_liouville_smooth (Ω : A₂) :
    Form.IsSmooth (actualWeinsteinLiouville Ω) := by
  intro p
  rw [inChart_model]
  exact (actualWeinsteinLiouvilleCLM Ω).contDiff.contDiffOn

/-- Its true manifold exterior derivative is the supplied fixed
ambient symplectic tensor and not a replacement derivative. -/
theorem actual_weinstein_liouville_exterior (Ω : A₂) (x : H) :
    Form.exteriorDerivative (actualWeinsteinLiouville Ω) x=Ω := by
  let L := actualWeinsteinLiouvilleCLM Ω
  let J : H→L[ℝ]Dual H := (unbundleOne (E:=H)).toContinuousLinearMap.comp L
  have hD : DifferentiableAt ℝ (L : H→A₁) x := L.differentiableAt
  have he : (fun y=>unbundleOne (L y))=J := rfl
  have hs (u v : H) : Ω ![u,v] = -Ω ![v,u] := by
    rw [←nativePairContraction_eval,←nativePairContraction_eval,nativePairContraction_swap]
  rw [exteriorDerivative_model]
  change extDeriv (L : H→A₁) x=Ω
  apply ContinuousAlternatingMap.ext
  intro z
  have hz : z=![z 0,z 1] := by funext i;fin_cases i <;> rfl
  rw [hz,←dCoordinate_unbundleOne_eq_extDeriv _ hD,he,dCoordinate,J.hasFDerivAt.fderiv]
  change unbundleOne (L (z 0)) (z 1)-unbundleOne (L (z 1)) (z 0)=Ω ![z 0,z 1]
  rw [unbundleOne_apply,unbundleOne_apply]
  change (1/2:ℝ)*Ω ![z 0,z 1]-(1/2:ℝ)*Ω ![z 1,z 0]=Ω ![z 0,z 1]
  rw [hs (z 1) (z 0)]
  ring

section Sphere
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {n : ℕ} [Fact (Module.finrank ℝ K=n+1)]
local notation "S" => Metric.sphere (0:K) 1
local notation "V" => (EuclideanSpace ℝ (Fin n))
local notation "IV" => 𝓘(ℝ,V)
local notation "IK" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "B₂" => (K [⋀^Fin 2]→L[ℝ]ℝ)

def actualWeinsteinSphereContactPotential (Ω : B₂) : Form V S 1 :=
  Form.pullback (fun p : S=>p.val) (actualWeinsteinLiouville Ω)

theorem actual_weinstein_radial_liouville_eval (Ω : B₂)
    (r : S→ℝ) (hr : ContMDiff IV IR ∞ r) (p : S) (v : V) :
    Form.eval₁ (Form.pullback (actualWeinsteinSphereRadialGraph r) (actualWeinsteinLiouville Ω)) p v=
      (r p)^2*Form.eval₁ (actualWeinsteinSphereContactPotential (n:=n) Ω) p v := by
  let J := actualWeinsteinSpherePush (n:=n) p
  let D := actualWeinsteinRadialPush (n:=n) r p
  let s := r p
  let a := actualWeinsteinRadiusDifferential (n:=n) r p v
  let A := actualWeinsteinLiouville Ω
  let G := actualWeinsteinSphereRadialGraph r
  have hL : Form.eval₁ (Form.pullback G A) p v=Form.eval₁ A (G p) (D v) := by
    change A (G p) (fun i : Fin 1=>D (![v] i))=A (G p) ![D v]
    congr 1
    funext i
    fin_cases i
    rfl
  have hR : Form.eval₁ (actualWeinsteinSphereContactPotential (n:=n) Ω) p v=
      Form.eval₁ A p.val (J v) := by
    change A p.val (fun i : Fin 1=>J (![v] i))=A p.val ![J v]
    congr 1
    funext i
    fin_cases i
    rfl
  change Form.eval₁ (Form.pullback G A) p v=_
  rw [hL,hR]
  change (1/2:ℝ)*Ω ![s•p.val,D v]=s^2*((1/2:ℝ)*Ω ![p.val,J v])
  have hD : D v=s•J v+a•p.val := actual_weinstein_radial_push_formula r hr p v
  rw [hD]
  let B := nativePairContraction Ω
  change (1/2:ℝ)*Ω ![s•p.val,s•J v+a•p.val]=s^2*((1/2:ℝ)*Ω ![p.val,J v])
  rw [←nativePairContraction_eval,←nativePairContraction_eval]
  change (1/2:ℝ)*B (s•p.val) (s•J v+a•p.val)=s^2*((1/2:ℝ)*B p.val (J v))
  rw [map_smul]
  change (1/2:ℝ)*(s*(B p.val (s•J v+a•p.val)))=s^2*((1/2:ℝ)*B p.val (J v))
  rw [map_add,map_smul,map_smul]
  change (1/2:ℝ)*(s*(s*B p.val (J v)+a*B p.val p.val))=s^2*((1/2:ℝ)*B p.val (J v))
  rw [show B p.val p.val=0 from nativePairContraction_self Ω p.val]
  ring

theorem actual_weinstein_radial_liouville_pullback (Ω : B₂)
    (r : S→ℝ) (hr : ContMDiff IV IR ∞ r) :
    Form.pullback (actualWeinsteinSphereRadialGraph r) (actualWeinsteinLiouville Ω)=
      fun p=>r p^2 • actualWeinsteinSphereContactPotential (n:=n) Ω p := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro z
  have hz : z=![z 0] := by funext i;fin_cases i;rfl
  rw [hz]
  exact actual_weinstein_radial_liouville_eval Ω r hr p (z 0)

theorem actual_weinstein_radial_liouville_twoform (Ω : B₂)
    (r : S→ℝ) (hr : ContMDiff IV IR ∞ r) (p : S) :
    Form.exteriorDerivative
        (fun p=>r p^2 • actualWeinsteinSphereContactPotential (n:=n) Ω p) p =
      Ω.compContinuousLinearMap (actualWeinsteinRadialPush (n:=n) r p) := by
  rw [←actual_weinstein_radial_liouville_pullback Ω r hr]
  have h := exteriorDerivative_pullback_onOpen (actualWeinsteinSphereRadialGraph r)
    isOpen_univ (actual_weinstein_radial_graph_smooth r hr).contMDiffOn
      (actualWeinsteinLiouville Ω) (actual_weinstein_liouville_smooth Ω) p (mem_univ p)
  rw [actual_weinstein_liouville_exterior] at h
  exact h

/-- The original sphere uses its actual stereographic manifold. Its
arbitrary positive multiplicative contact change is now an actual
radial graph and literal Liouville restriction, not a constant
coefficient approximation. -/
theorem exists_actual_positive_conformal_sphere_liouville_graph (Ω : B₂)
    (f : S→ℝ) (hf : ContMDiff IV IR ∞ f) (hp : ∀p,0<f p) :
    ∃ r : S→ℝ,ContMDiff IV IR ∞ r ∧ (∀p,0<r p) ∧ (∀p,r p^2=f p) ∧
      IsCompact (range (actualWeinsteinSphereRadialGraph r)) ∧
      IsClosedEmbedding (actualWeinsteinSphereRadialGraph r) ∧
      (∀ p,(1/2:ℝ) • actualWeinsteinSphereRadialGraph r p∉
        LinearMap.range (actualWeinsteinRadialPush (n:=n) r p).toLinearMap) ∧
      Form.pullback (actualWeinsteinSphereRadialGraph r) (actualWeinsteinLiouville Ω)=
        fun p=>f p • actualWeinsteinSphereContactPotential (n:=n) Ω p := by
  let r : S→ℝ := fun p=>Real.exp (Real.log (f p)/2)
  have hl : ContMDiff IV IR ∞ (fun p=>Real.log (f p)) := by
    intro p
    exact (((Real.contDiffAt_log.mpr (hp p).ne').contMDiffAt).comp p hf.contMDiffAt).contMDiffWithinAt
  let D : ℝ→L[ℝ]ℝ := (1:ℝ→L[ℝ]ℝ).smulRight (2:ℝ)⁻¹
  have eD (x : ℝ) : D x=x/2 := rfl
  have hR := Real.contDiff_exp.contMDiff.comp (D.contDiff.contMDiff.comp hl)
  have heq : Real.exp ∘ (D ∘ fun p : S=>Real.log (f p))=r := funext (fun p=>congrArg Real.exp (eD _))
  have hr : ContMDiff IV IR ∞ r := heq ▸ hR
  have hpos (p : S) : 0<r p := Real.exp_pos _
  have hs (p : S) : r p^2=f p := by
    unfold r
    rw [pow_two,←Real.exp_add,show Real.log (f p)/2+Real.log (f p)/2=Real.log (f p) by ring,
      Real.exp_log (hp p)]
  obtain ⟨hc,he⟩ := actual_weinstein_radial_graph_compact r hr hpos
  refine ⟨r,hr,hpos,hs,hc,he,actual_weinstein_radial_transverse r hr hpos,?_⟩
  rw [actual_weinstein_radial_liouville_pullback Ω r hr]
  funext p
  rw [hs]

#print axioms actual_weinstein_liouville_exterior
#print axioms actual_weinstein_radial_liouville_pullback
#print axioms actual_weinstein_radial_liouville_twoform
#print axioms exists_actual_positive_conformal_sphere_liouville_graph
end Sphere
end CannasHarness.Smooth.Ch11ActualRadialLiouville

