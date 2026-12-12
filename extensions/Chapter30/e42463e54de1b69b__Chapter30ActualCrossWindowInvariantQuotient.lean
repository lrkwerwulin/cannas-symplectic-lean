import CannasHarness.Chapter30ActualCrossWindowInvariantOpenDiffeomorph
import CannasHarness.Chapter30ActualPhaseImageLevelOrbitQuotient

/-! Genuine quotient maps by the unmodified common group. An
equivariant actual invariant open diffeomorphism produces a
homeomorphism of its two literal orbit quotients, with formulas
on both sets of representatives. The same-fiber construction
also identifies an open image in any original quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30ActualLiteralImageLevelOrbitQuotient

section OriginalOpenChart
variable {H L Q : Type*} [Group H] [TopologicalSpace L] [TopologicalSpace Q] [MulAction H L]

@[reducible]
def actualCrossWindowInvariantOpenAction (U : Opens L)
    (hU : ∀ (k : H) (x : L),k•x∈U ↔ x∈U) : MulAction H U where
  smul k x := ⟨k•x.val,(hU k x.val).mpr x.property⟩
  one_smul x := Subtype.ext (one_smul H x.val)
  mul_smul k l x := Subtype.ext (mul_smul k l x.val)

structure ActualLiteralOpenOrbitQuotientChart (H : Type*) [Group H] [MulAction H L] (f : L→Q) where
  carrier : Opens Q
  exact_image : (carrier:Set Q)=range f
  chart : ActualNativeOrbitQuotient H L ≃ₜ carrier
  values : ∀ x,(chart (actualNativeOrbitClass (G:=H) x)).val=f x

theorem exists_actual_literal_open_orbit_quotient_chart
    (f : L→Q) (hO : IsOpenMap f) (hf : Continuous f)
    (hFib : ∀ x y,f x=f y ↔ x∈MulAction.orbit H y) :
    Nonempty (ActualLiteralOpenOrbitQuotientChart H f) := by
  let V : Opens Q := ⟨range f,hO.isOpen_range⟩
  let b : L→V := fun x=>⟨f x,mem_range_self x⟩
  let q : L→ActualNativeOrbitQuotient H L := actualNativeOrbitClass (G:=H)
  have hb : IsOpenQuotientMap b := by
    refine ⟨?_,hf.subtype_mk _,hO.subtype_mk _⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩
  have hSame (x y : L) : q x=q y ↔ b x=b y :=
    (actual_native_orbit_class_eq_iff (G:=H) x y).trans
      ((hFib x y).symm.trans ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩)
  obtain ⟨e,he,_⟩ := actual_same_fiber_quotient_homeomorph q b
    isQuotientMap_quotient_mk' hb.isQuotientMap hSame
  exact ⟨⟨V,rfl,e,fun x=>congrArg Subtype.val (he x)⟩⟩
end OriginalOpenChart

section TwoWindow
variable {G H D E K₁ K₂ L₁ L₂ M : Type*} [CommGroup G] [Group H]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [TopologicalSpace L₁] [ChartedSpace K₁ L₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [TopologicalSpace L₂] [ChartedSpace K₂ L₂]
  [MulAction H L₁] [MulAction H L₂]
variable {ψ : SmoothAction D G E M} {a₁ : L₁→M} {a₂ : L₂→M}
  {g : G} {u : L₁} {v : L₂}
  {A : ActualCrossWindowPhaseLift (K₁:=K₁) (K₂:=K₂) ψ a₁ a₂ g u v}
  (P : ActualCrossWindowInvariantOpenDiffeomorph (H:=H) A)

theorem actual_cross_window_invariant_open_orbit_homeomorph :
    letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
    letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
    ∃ e : ActualNativeOrbitQuotient H P.source≃ₜActualNativeOrbitQuotient H P.target,
      (∀ x : P.source,
        e (actualNativeOrbitClass (G:=H) x)=actualNativeOrbitClass (G:=H) (P.diffeo x)) ∧
      ∀ y : P.target,
        e.symm (actualNativeOrbitClass (G:=H) y)=actualNativeOrbitClass (G:=H) (P.diffeo.symm y) := by
  letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
  letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
  let F := P.diffeo.toHomeomorph
  let q : P.source→ActualNativeOrbitQuotient H P.source := actualNativeOrbitClass (G:=H)
  let r : P.target→ActualNativeOrbitQuotient H P.target := actualNativeOrbitClass (G:=H)
  have hF (k : H) (x : P.source) : F (k•x)=k•F x := Subtype.ext (P.equivariant k x)
  have hOrb (x y : P.source) : x∈MulAction.orbit H y ↔ F x∈MulAction.orbit H (F y) := by
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,(hF k y).symm.trans (congrArg F hk)⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,F.injective ((hF k y).trans hk)⟩
  have hSame (x y : P.source) : q x=q y ↔ r (F x)=r (F y) :=
    (actual_native_orbit_class_eq_iff (G:=H) x y).trans
      ((hOrb x y).trans (actual_native_orbit_class_eq_iff (G:=H) (F x) (F y)).symm)
  have hr : IsQuotientMap r := isQuotientMap_quotient_mk'
  obtain ⟨e,he,he'⟩ := actual_same_fiber_quotient_homeomorph q (r∘F) isQuotientMap_quotient_mk'
    (hr.comp F.isQuotientMap) hSame
  refine ⟨e,he,fun y=>?_⟩
  have h := he' (F.symm y)
  change e.symm (r (F (F.symm y)))=q (F.symm y) at h
  rw [F.apply_symm_apply] at h
  exact h

/-- With the genuine original quotient anchor commuting pointwise,
the two finite quotient models identify the very same open
original subset, compatibly with the actual quotient transition. -/
theorem actual_cross_window_genuine_open_quotient_commutes
    {Q : Type*} [TopologicalSpace Q] (f : P.source→Q) (h : P.target→Q)
    (he : ∀ x,f x=h (P.diffeo x))
    (C₁ : letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
      ActualLiteralOpenOrbitQuotientChart H f)
    (C₂ : letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
      ActualLiteralOpenOrbitQuotientChart H h) :
    letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
    letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
    ∃ (e : ActualNativeOrbitQuotient H P.source≃ₜActualNativeOrbitQuotient H P.target)
      (χ₂ : ActualNativeOrbitQuotient H P.target≃ₜC₁.carrier),
      (C₁.carrier:Set Q)=(C₂.carrier:Set Q) ∧
      (∀ x,(χ₂ (actualNativeOrbitClass (G:=H) x)).val=h x) ∧
      (∀ x,e (actualNativeOrbitClass (G:=H) x)=actualNativeOrbitClass (G:=H) (P.diffeo x)) ∧
      (∀ y,e.symm (actualNativeOrbitClass (G:=H) y)=actualNativeOrbitClass (G:=H) (P.diffeo.symm y)) ∧
      (χ₂ : ActualNativeOrbitQuotient H P.target→C₁.carrier)∘e=(C₁.chart : ActualNativeOrbitQuotient H P.source→C₁.carrier) := by
  letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
  letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
  obtain ⟨e,hE,hEinv⟩ := actual_cross_window_invariant_open_orbit_homeomorph P
  have hSet : (C₁.carrier:Set Q)=(C₂.carrier:Set Q) := by
    rw [C₁.exact_image,C₂.exact_image]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨P.diffeo x,(he x).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := P.diffeo.surjective x
      exact ⟨y,he y⟩
  let χ₂ : ActualNativeOrbitQuotient H P.target≃ₜC₁.carrier :=
    C₂.chart.trans (Homeomorph.setCongr hSet.symm)
  have hχ (x : P.target) : (χ₂ (actualNativeOrbitClass (G:=H) x)).val=h x := C₂.values x
  refine ⟨e,χ₂,hSet,hχ,hE,hEinv,?_⟩
  funext q
  have hq : Surjective (actualNativeOrbitClass (G:=H) : P.source→ActualNativeOrbitQuotient H P.source) :=
    Quotient.mk_surjective
  obtain ⟨x,rfl⟩ := hq q
  apply Subtype.ext
  change (χ₂ (e (actualNativeOrbitClass (G:=H) x))).val=(C₁.chart (actualNativeOrbitClass (G:=H) x)).val
  rw [hE x,hχ,C₁.values,he x]

end TwoWindow

#print axioms ActualLiteralOpenOrbitQuotientChart
#print axioms exists_actual_literal_open_orbit_quotient_chart
#print axioms actual_cross_window_invariant_open_orbit_homeomorph
#print axioms actual_cross_window_genuine_open_quotient_commutes
end CannasHarness.Smooth.Ch30ActualCrossWindow
