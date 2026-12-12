import CannasHarness.Chapter11ActualRadialLiouville
import CannasHarness.Chapter27NativeSmoothClosedPullback

/-! Actual contact type of a compact positive radial graph:
the true tangent space and Liouville vector span the ambient
symplectic vector space, and its native contact nondegeneracy is
proved from that decomposition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Metric Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace CannasHarness.Smooth.Ch11ActualRadialContactType
open Ch11ActualPositiveSphereRadialGraph Ch11ActualRadialLiouville
open Ch27NativePullback Ch16LocalExteriorCalculus Ch30ActualCircleCoupling
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {n : ℕ} [Fact (Module.finrank ℝ K=n+1)]
local notation "S" => Metric.sphere (0:K) 1
local notation "V" => (EuclideanSpace ℝ (Fin n))
local notation "IV" => 𝓘(ℝ,V)
local notation "IK" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "B₂" => (K [⋀^Fin 2]→L[ℝ]ℝ)

def actualWeinsteinRadialLiouvilleDirection (r : S→ℝ) (p : S) : K :=
  (1/2:ℝ) • actualWeinsteinSphereRadialGraph r p

/-- The actual tangent image together with the actual radial
Liouville vector covers every ambient tangent vector. -/
theorem actual_weinstein_radial_tangent_liouville_span (r : S→ℝ)
    (hr : ContMDiff IV IR ∞ r) (hp : ∀p,0<r p) (p : S) (z : K) :
    ∃ (u : V) (s : ℝ),z=actualWeinsteinRadialPush (n:=n) r p u+
      s • actualWeinsteinRadialLiouvilleDirection r p := by
  let k := inner ℝ p.val z
  let v := (r p)⁻¹ • (z-k • p.val)
  have hinner : inner ℝ p.val p.val=1 := by
    rw [real_inner_self_eq_norm_sq,actual_weinstein_sphere_norm,one_pow]
  have hep : inner ℝ p.val v=0 := by
    change inner ℝ p.val ((r p)⁻¹ • (z-k•p.val))=0
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,hinner,mul_one]
    change (r p)⁻¹ * (k-k)=0
    rw [sub_self,mul_zero]
  have hm : v ∈ (ℝ ∙ (p.val:K))ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hep
  rw [←range_mfderiv_coe_sphere (n:=n) p] at hm
  obtain ⟨u,hu⟩ := hm
  have hur : actualWeinsteinSpherePush (n:=n) p u=v := hu
  let a := actualWeinsteinRadiusDifferential (n:=n) r p u
  let t := (k-a)*(2:ℝ)/(r p)
  refine ⟨u,t,?_⟩
  rw [actual_weinstein_radial_push_formula r hr p u,hur]
  change z=r p • ((r p)⁻¹ • (z-k•p.val))+a•p.val+
    t • ((1/2:ℝ) • (r p•p.val))
  rw [smul_smul,mul_inv_cancel₀ (hp p).ne',one_smul,smul_smul,smul_smul,add_assoc,←add_smul]
  have he : a+(t*(1/2:ℝ))*r p=k := by
    dsimp [t]
    field_simp [(hp p).ne']
    ring
  rw [he,sub_add_cancel]

theorem actual_weinstein_radial_contact_type (Ω : B₂)
    (hΩ : ∀u : K,(∀v : K,Ω ![u,v]=0)→u=0)
    (r : S→ℝ) (hr : ContMDiff IV IR ∞ r) (hp : ∀p,0<r p) :
    Form.IsContactForm (Form.pullback (E:=V) (actualWeinsteinSphereRadialGraph r) (actualWeinsteinLiouville Ω)) := by
  let g := actualWeinsteinSphereRadialGraph r
  let A := actualWeinsteinLiouville Ω
  let α : Form V S 1 := Form.pullback g A
  let B := nativePairContraction Ω
  have hg := actual_weinstein_radial_graph_smooth r hr
  refine ⟨native_pullback_smooth g hg A (actual_weinstein_liouville_smooth Ω),?_⟩
  intro p
  let D := actualWeinsteinRadialPush (n:=n) r p
  let Y := actualWeinsteinRadialLiouvilleDirection r p
  let L := (B Y).comp D
  have hY : Y∉LinearMap.range D.toLinearMap := actual_weinstein_radial_transverse r hr hp p
  have hY₀ : Y≠0 := by
    intro h
    apply hY
    exact ⟨0,D.map_zero.trans h.symm⟩
  have hSpan := actual_weinstein_radial_tangent_liouville_span r hr hp p
  have hΛ (u : V) : Form.eval₁ α p u=L u := by
    change A (g p) (fun i : Fin 1=>D (![u] i))=L u
    have hi : (fun i : Fin 1=>D (![u] i))=![D u] := by funext i;fin_cases i;rfl
    rw [hi]
    change Form.eval₁ A (g p) (D u)=_
    rw [actual_weinstein_liouville_eval]
    change (1/2:ℝ)*Ω ![g p,D u]=B Y (D u)
    rw [←nativePairContraction_eval,show Y=(1/2:ℝ)•g p from rfl,map_smul]
    rfl
  have hD : Form.exteriorDerivative α p=Ω.compContinuousLinearMap D := by
    have h := exteriorDerivative_pullback_onOpen g isOpen_univ hg.contMDiffOn A
      (actual_weinstein_liouville_smooth Ω) p (mem_univ p)
    rw [actual_weinstein_liouville_exterior] at h
    exact h
  have hEvalD (u v : V) : Form.eval₂ (Form.exteriorDerivative α) p u v=B (D u) (D v) := by
    change Form.exteriorDerivative α p ![u,v]=_
    rw [hD,nativePairContraction_eval]
    change Ω (fun i : Fin 2=>D (![u,v] i))=Ω ![D u,D v]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hNonzero : ∃ v : V,L v≠0 := by
    by_contra! h
    have hAll (z : K) : B Y z=0 := by
      obtain ⟨v,s,hs⟩ := hSpan z
      change z=D v+s•Y at hs
      rw [hs,map_add,map_smul]
      change L v+s*B Y Y=0
      rw [h,nativePairContraction_self,mul_zero,add_zero]
    exact hY₀ (hΩ Y (fun v=>(nativePairContraction_eval Ω Y v).symm.trans (hAll v)))
  obtain ⟨v,hv⟩ := hNonzero
  constructor
  · intro hZ
    have hA := congrArg (fun F : V [⋀^Fin 1]→L[ℝ]ℝ=>F ![v]) hZ
    change Form.eval₁ α p v=0 at hA
    exact hv ((hΛ v).symm.trans hA)
  · intro u hu hOrtho
    let v₀ := (L v)⁻¹ • v
    have hv₀ : L v₀=1 := by
      change L ((L v)⁻¹ • v)=1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
    have hLu : L u=0 := (hΛ u).symm.trans hu
    let c := B (D u) (D v₀)
    have hDuv (w : V) : B (D u) (D w)=L w*c := by
      let q := w-L w•v₀
      have hLq : Form.eval₁ α p q=0 := by
        rw [hΛ]
        change L (w-L w•v₀)=0
        rw [map_sub,map_smul,smul_eq_mul,hv₀,mul_one,sub_self]
      have hz := hOrtho q hLq
      rw [hEvalD] at hz
      change B (D u) (D (w-L w•v₀))=0 at hz
      rw [map_sub,map_smul,map_sub,map_smul] at hz
      exact sub_eq_zero.mp hz
    let z := D u-c•Y
    have hzt (w : V) : B z (D w)=0 := by
      change B (D u-c•Y) (D w)=0
      rw [map_sub,map_smul]
      change B (D u) (D w)-c*L w=0
      rw [hDuv]
      ring
    have hzy : B z Y=0 := by
      change B (D u-c•Y) Y=0
      rw [map_sub,map_smul]
      change B (D u) Y-c*B Y Y=0
      rw [nativePairContraction_self,mul_zero,sub_zero,
        nativePairContraction_swap Ω (D u) Y]
      change -L u=0
      rw [hLu,neg_zero]
    have hzFull (w : K) : B z w=0 := by
      obtain ⟨s,t,hs⟩ := hSpan w
      change w=D s+t•Y at hs
      rw [hs,map_add,map_smul,hzt,hzy,smul_zero,add_zero]
    have hz := hΩ z (fun w=>(nativePairContraction_eval Ω z w).symm.trans (hzFull w))
    have he : D u=c•Y := sub_eq_zero.mp hz
    have hc : c=0 := by
      by_contra hn
      apply hY
      refine ⟨c⁻¹ • u,?_⟩
      change D (c⁻¹ • u)=Y
      rw [map_smul,he,smul_smul,inv_mul_cancel₀ hn,one_smul]
    have h := actual_weinstein_radial_push_injective r hr hp p
    apply h
    rw [he,hc,zero_smul,map_zero]

#print axioms actual_weinstein_radial_tangent_liouville_span
#print axioms actual_weinstein_radial_contact_type
end CannasHarness.Smooth.Ch11ActualRadialContactType

