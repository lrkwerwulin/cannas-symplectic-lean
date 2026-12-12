import CannasHarness.Chapter11HoferNativeCharacteristicAdaptedTangentFrame

/-! Independent expanded checks for the true height-slice plane,
the exact cylindrical J, and failure at characteristic singularities. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
noncomputable section
open Function Set Manifold
open scoped Manifold ContDiff Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_hofer_native_product_CR_columns_raw
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (u : P→M) (a : P→ℝ) (z : P) (hu : MDifferentiableAt IP IE u z) (ha : DifferentiableAt ℝ a z) :
    let F (x : P) := (a x,u x)
    let D : P→L[ℝ](ℝ×E) := mfderiv IP (ModelWithCorners.prod IR IE) F z
    let v := D (1,0)
    let p := u z
    let r : E := R.atPoint p
    CylindricalCRAt α R (J p) u a z ↔
      D (0,1)=(-Form.eval₁ α p v.2,v.1 • r+J p (v.2-Form.eval₁ α p v.2 • r)) := by
  let D : P→L[ℝ](ℝ×E) := mfderiv IP (ModelWithCorners.prod IR IE) (fun x : P=>(a x,u x)) z
  let v := D (1,0)
  let p := u z
  let r : E := R.atPoint p
  have h : CylindricalCRAt α R (J p) u a z ↔ D (0,1)=nativeCylindricalJAt α R J p v :=
    actual_native_symplectization_CR_iff_product_equation α R hR J hJ u a z hu ha
  have hEq : nativeCylindricalJAt α R J p v=
      (-Form.eval₁ α p v.2,v.1 • r+J p (v.2-Form.eval₁ α p v.2 • r)) := by
    have h := native_cylindrical_J_at_apply α R J p v.1 v.2
    rw [reebProjection_apply] at h
    exact h
  rw [hEq] at h
  exact h

variable [FiniteDimensional ℝ E]

theorem actual_hofer_height_slice_transversality_raw
    (he : Module.finrank ℝ E=3) (α : Form E M 1)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (ι : P→M) (height : ℝ) (p : P) (hι : MDifferentiableAt IP IE ι p)
    (hInj : Injective (mfderiv IP IE ι p)) :
    let L := (show P→L[ℝ](ℝ×E) from
      mfderiv IP (ModelWithCorners.prod IR IE) (fun x : P=>(height,ι x)) p).toLinearMap.range
    let A := nativeCylindricalJAt α R J (ι p)
    (Disjoint L (L.map A.toLinearMap) ∧ L ⊔ L.map A.toLinearMap=⊤) ↔
      ∃ v : P,Form.eval₁ α (ι p) (mfderiv IP IE ι p v)≠0 := by
  change (Disjoint (nativeHeightDiskTangent (E:=E) ι height p)
      ((nativeHeightDiskTangent (E:=E) ι height p).map (nativeCylindricalJAt α R J (ι p)).toLinearMap) ∧ _)
      ↔ _
  rw [←codisjoint_iff]
  let h := actual_native_characteristic_disk_slice_totally_real_iff he α R hR J hJ hJ₂ ι height p hι hInj
  exact ⟨fun h' => h.mp ⟨h'.1,h'.2⟩,fun h' => ⟨(h.mpr h').1,(h.mpr h').2⟩⟩

theorem actual_hofer_characteristic_singularity_not_totally_real_raw
    (he : Module.finrank ℝ E=3) (α : Form E M 1)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (ι : P→M) (height : ℝ) (p : P) (hι : MDifferentiableAt IP IE ι p)
    (hInj : Injective (mfderiv IP IE ι p))
    (hSing : ∀ v : P,Form.eval₁ α (ι p) (mfderiv IP IE ι p v)=0) :
    let L := (show P→L[ℝ](ℝ×E) from
      mfderiv IP (ModelWithCorners.prod IR IE) (fun x : P=>(height,ι x)) p).toLinearMap.range
    let A := nativeCylindricalJAt α R J (ι p)
    ¬IsCompl L (L.map A.toLinearMap) := by
  change ¬IsCompl (nativeHeightDiskTangent (E:=E) ι height p)
    ((nativeHeightDiskTangent (E:=E) ι height p).map (nativeCylindricalJAt α R J (ι p)).toLinearMap)
  intro h
  obtain ⟨v,hv⟩ := (actual_native_characteristic_disk_slice_totally_real_iff he α R hR J hJ hJ₂
    ι height p hι hInj).mp h
  exact hv (hSing v)

omit [FiniteDimensional ℝ E] in
theorem actual_hofer_regular_characteristic_region_raw
    (α : Form E M 1) (hα : α.IsSmooth) (ι : P→M) {U : Set P}
    (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U) :
    IsOpen {p : P|p∈U ∧ ∃ v : P,Form.eval₁ α (ι p) (mfderiv IP IE ι p v)≠0} :=
  native_characteristic_tangent_regularity_isOpen α hα ι hU hι

#print axioms actual_hofer_native_product_CR_columns_raw
#print axioms actual_hofer_height_slice_transversality_raw
#print axioms actual_hofer_characteristic_singularity_not_totally_real_raw
#print axioms actual_hofer_regular_characteristic_region_raw
#print axioms actual_native_cayley_regular_boundary_target_frame
