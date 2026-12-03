/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.ModularFullCuspSlots

/-! # Cusp cardinality is unchanged between good characteristics

The actual Laurent charts give surjections from one finite arithmetic slot
set onto the cusp places. Their equality relation is the same congruence in
every characteristic prime to the level. This constructs a genuine bijection
of the cusp sets over any two algebraically closed coefficient fields.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ModularCurve.FullCuspCardinality
open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open IntervalsTuran.OriginalProof.Section2.ModularFullCuspSlots.Source.SlotExhaustModC

theorem nonempty_equiv_of_surjective_same_fibers {X Y Z : Type*}
    (f : X → Y) (g : X → Z) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfg : ∀ x x', f x = f x' ↔ g x = g x') : Nonempty (Y ≃ Z) := by
  classical
  let h : Y → Z := fun y => g (hf y).choose
  have hspec (y : Y) : f (hf y).choose = y := (hf y).choose_spec
  refine ⟨Equiv.ofBijective h ⟨?_, ?_⟩⟩
  · intro y y' heq
    have he := (hfg (hf y).choose (hf y').choose).mpr heq
    simpa only [hspec] using he
  · intro z
    obtain ⟨x, rfl⟩ := hg z
    refine ⟨f x, ?_⟩
    exact (hfg (hf (f x)).choose x).mp (hspec (f x))

abbrev Slot (N : ℕ) := {s : (Σ _ : ℕ, ℕ) // s ∈ slotFinset N}

def SameSlot {N : ℕ} (s t : Slot N) : Prop :=
  s.val.1 = t.val.1 ∧ s.val.2 ≡ t.val.2 [MOD Nat.gcd s.val.1 (N / s.val.1)]

variable (K : Type*) [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N]

local instance : Algebra K (modularFunctionFieldFullC K N) :=
  (modularFunctionFieldFullC K N).toSubalgebra.algebra

abbrev Cusps := {P : Place K (modularFunctionFieldFullC K N) // P.ord (jF K N) < 0}

variable [NeZero (N : K)]

theorem exists_slot_map :
    ∃ f : Slot N → Cusps K N, Function.Surjective f ∧
      ∀ s t, f s = f t ↔ SameSlot s t := by
  classical
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K N
  let ζ : Kˣ := (hz.isUnit (NeZero.ne N)).unit
  have hζ : IsPrimitiveRoot (ζ : K) N := by
    dsimp only [ζ]
    rw [IsUnit.unit_spec]
    exact hz
  choose nz ι place hι₁ hι₂ hword hordj using exists_slotData K N ζ hζ
  have hapos : ∀ s : Slot N, 0 < s.val.1 := fun s =>
    Nat.pos_of_ne_zero fun h => NeZero.ne N
      (Nat.eq_zero_of_zero_dvd (h ▸ ((mem_slotFinset s.val).mp s.property).1))
  have hfactor : ∀ s : Slot N, (0 : ℤ) <
      ((s.val.1 * Nat.gcd s.val.1 (N / s.val.1) : ℕ) : ℤ) := fun s => by
    exact_mod_cast Nat.mul_pos (hapos s) (Nat.gcd_pos_of_pos_left _ (hapos s))
  have hcusp : ∀ s : Slot N, (place s.val s.property).ord (jF K N) < 0 := by
    intro s
    have hdiv : 0 < N / s.val.1 := Nat.div_pos
      (Nat.le_of_dvd (NeZero.pos N) ((mem_slotFinset s.val).mp s.property).1) (hapos s)
    have hwidth : 0 < N / s.val.1 / Nat.gcd s.val.1 (N / s.val.1) := Nat.div_pos
      (Nat.le_of_dvd hdiv (Nat.gcd_dvd_right s.val.1 (N / s.val.1)))
      (Nat.gcd_pos_of_pos_right s.val.1 hdiv)
    rw [hordj s.val s.property]
    omega
  let f : Slot N → Cusps K N := fun s => ⟨place s.val s.property, hcusp s⟩
  have hkernel : ∀ s t, f s = f t ↔ SameSlot s t := by
    intro s t
    letI : NeZero s.val.1 := nz s.val s.property
    letI : NeZero t.val.1 := nz t.val t.property
    have hs := (mem_slotFinset s.val).mp s.property
    have ht := (mem_slotFinset t.val).mp t.property
    rw [Subtype.ext_iff]
    exact slotOrbit K N ζ hζ s.val.1 s.val.2 hs.1 t.val.1 t.val.2 ht.1
      (ι s.val s.property) (ι t.val t.property)
      (hι₁ s.val s.property) (hι₂ s.val s.property)
      (hι₁ t.val t.property) (hι₂ t.val t.property)
      (place s.val s.property) (place t.val t.property)
      _ _ (hfactor s) (hfactor t) (hword s.val s.property) (hword t.val t.property)
  refine ⟨f, ?_, hkernel⟩
  intro P
  obtain ⟨a, b, ha, hb, hg, hna, ι', hι'₁, hι'₂, hword'⟩ :=
    main_exhaustion K N ζ hζ P.val P.property
  letI : NeZero a := hna
  let s : Slot N := ⟨⟨a, b⟩, (mem_slotFinset _).mpr ⟨ha, hb, hg⟩⟩
  refine ⟨s, Subtype.ext ?_⟩
  apply (slotOrbit K N ζ hζ a b ha a b ha (ι s.val s.property) ι'
    (hι₁ s.val s.property) (hι₂ s.val s.property) hι'₁ hι'₂
    (place s.val s.property) P.val _ _ (hfactor s) (hfactor s)
    (hword s.val s.property) hword').mpr
  exact ⟨rfl, Nat.ModEq.refl _⟩

theorem nonempty_equiv (K' : Type*) [Field K'] [IsAlgClosed K'] [NeZero (N : K')] :
    Nonempty (Cusps K N ≃ Cusps K' N) := by
  obtain ⟨f, hf, hfib⟩ := exists_slot_map K N
  obtain ⟨g, hg, hgib⟩ := exists_slot_map K' N
  exact nonempty_equiv_of_surjective_same_fibers f g hf hg
    (fun s t => (hfib s t).trans (hgib s t).symm)

theorem natCard_eq (K' : Type*) [Field K'] [IsAlgClosed K'] [NeZero (N : K')] :
    Nat.card (Cusps K N) = Nat.card (Cusps K' N) :=
  Nat.card_congr (nonempty_equiv K N K').some

end ModularCurve.FullCuspCardinality
