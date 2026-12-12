import CannasHarness.Chapter11HoferNativeLogPolarGeometry
import CannasHarness.Chapter11HoferNativeFiniteHalfCylinderTails

/-! A given genuine smooth pseudoholomorphic plane in its actual
Cartesian component equations. A real tangent-complex J acts on
the contact plane. The ordered conformal logarithmic polar
pullback is a genuine periodic open-half-cylinder lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4900000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Function Filter
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

structure NativeWholePlaneCRMap (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E) where
  u : P→M
  a : P→ℝ
  smooth_u : ContMDiff IP IE ∞ u
  smooth_a : ContDiff ℝ ∞ a
  equations : ∀ z : P,CylindricalCRAt α R (J (u z)) u a z

/-- The actual ordered CR equations are invariant under a paired
direction and its positive quarter turn, using J²=-Id only on
the genuine contact plane. -/
theorem actual_native_CR_rotated_direction_equations
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E)
    (hJ2 : ∀ (p : M) (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (u : P→M) (a : P→ℝ) (z : P) (h : CylindricalCRAt α R (J (u z)) u a z) (v : P) :
    let D : P→L[ℝ]E := mfderiv IP IE u z
    let w := nativeHoferQuarterTurn v
    fderiv ℝ a z v=Form.eval₁ α (u z) (D w) ∧
    fderiv ℝ a z w= -Form.eval₁ α (u z) (D v) ∧
    reebProjection α R (u z) (D w)=J (u z) (reebProjection α R (u z) (D v)) := by
  let p := u z
  let D : P→L[ℝ]E := mfderiv IP IE u z
  let A : P→L[ℝ]ℝ := fderiv ℝ a z
  let H := (reebProjection α R p).comp D
  let B : E→L[ℝ]ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0:Fin 1)).symm (α p)
  have hB (x : E) : B x=Form.eval₁ α p x := by
    change (α p) (fun _=>x)=(α p) (![x] : Fin 1→E)
    congr 1
    funext i
    fin_cases i
    rfl
  have hS : A domainS=B (D domainT) := h.real_s.trans (hB _).symm
  have hT : A domainT= -B (D domainS) := h.real_t.trans (congrArg Neg.neg (hB _).symm)
  have hH : H domainT=J p (H domainS) := h.horizontal_t
  have hX : J p (H domainT)= -H domainS := hH ▸
    hJ2 p (H domainS) (reebProjection_in_contact_plane α R hR p (D domainS))
  have hv : v=v.1 • domainS+v.2 • domainT := by ext <;> simp [domainS,domainT]
  have hw : nativeHoferQuarterTurn v=(-v.2) • domainS+v.1 • domainT := by
    ext <;> simp [nativeHoferQuarterTurn,domainS,domainT]
  change A v=Form.eval₁ α p (D (nativeHoferQuarterTurn v)) ∧
    A (nativeHoferQuarterTurn v)= -Form.eval₁ α p (D v) ∧
    H (nativeHoferQuarterTurn v)=J p (H v)
  rw [←hB,←hB,hw]
  constructor
  · conv_lhs => rw [hv]
    simp only [map_add,map_smul,smul_eq_mul,hS,hT]
    ring
  constructor
  · conv_rhs => rw [hv]
    simp only [map_add,map_smul,smul_eq_mul,hS,hT]
    ring
  · conv_rhs => rw [hv]
    simp only [map_add,map_smul]
    rw [hX,hH]
    simp only [neg_smul,smul_neg]
    abel

/-- Exact native manifold and real chain rules for the lifted plane. -/
theorem actual_native_whole_plane_log_polar_derivatives
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeWholePlaneCRMap α R J) (z : P) :
    mfderiv IP IE (F.u∘nativeHoferLogPolar) z=
      (mfderiv IP IE F.u (nativeHoferLogPolar z)).comp (nativeHoferLogPolarDerivative z) ∧
    fderiv ℝ (F.a∘nativeHoferLogPolar) z=
      (fderiv ℝ F.a (nativeHoferLogPolar z)).comp (nativeHoferLogPolarDerivative z) := by
  have hχ := native_hofer_log_polar_hasFDerivAt z
  exact ⟨((F.smooth_u.mdifferentiable (by simp) _).hasMFDerivAt.comp z hχ.hasMFDerivAt).mfderiv,
    ((F.smooth_a.differentiable (by simp) _).hasFDerivAt.comp z hχ).fderiv⟩

theorem actual_native_whole_plane_log_polar_equations
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (hJ2 : ∀ (p : M) (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v)) (z : P) :
    CylindricalCRAt α R (J (F.u (nativeHoferLogPolar z)))
      (F.u∘nativeHoferLogPolar) (F.a∘nativeHoferLogPolar) z := by
  obtain ⟨hDU,hDA⟩ := actual_native_whole_plane_log_polar_derivatives α R (fun p v=>J p v) F z
  have h := actual_native_CR_rotated_direction_equations α R hR J hJ2 F.u F.a
    (nativeHoferLogPolar z) (F.equations _) (nativeHoferLogPolarDerivative z domainS)
  obtain ⟨hS,hT,hH⟩ := h
  have hRot := (native_hofer_log_polar_columns z).2
  rw [←hRot] at hS hT hH
  constructor
  · rw [hDU,hDA]
    exact hS
  · rw [hDU,hDA]
    exact hT
  · rw [hDU]
    exact hH

def nativeWholePlaneOuterLogCylinder
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (hJ2 : ∀ (p : M) (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v)) : NativeHalfStripCRMap α R (fun p v=>J p v) where
  u := F.u∘nativeHoferLogPolar
  a := F.a∘nativeHoferLogPolar
  smooth_u := (F.smooth_u.comp native_hofer_log_polar_smooth.contMDiff).contMDiffOn
  smooth_a := (F.smooth_a.comp native_hofer_log_polar_smooth).contDiffOn
  equations := fun z _=>actual_native_whole_plane_log_polar_equations α R hR J hJ2 F z

theorem native_hofer_log_polar_seam {X : Type*} (f : P→X) (s : ℝ) :
    Function.Periodic (fun t : ℝ=>f (nativeHoferLogPolar (s,t))) 1 :=
  fun t=>congrArg f (native_hofer_log_polar_periodic s t)

#print axioms actual_native_CR_rotated_direction_equations
#print axioms actual_native_whole_plane_log_polar_derivatives
#print axioms actual_native_whole_plane_log_polar_equations
#print axioms nativeWholePlaneOuterLogCylinder
end CannasHarness.Smooth.Ch11HoferEnergy
