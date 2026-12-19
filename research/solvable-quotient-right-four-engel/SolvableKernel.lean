import Target
import Mathlib.GroupTheory.Solvable

namespace RightFourEngel

private theorem map_engel_word {G H : Type*} [Group G] [Group H]
    (f : G →* H) (a x : G) (n : ℕ) :
    f (engelWord a x n) = engelWord (f a) (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [engelWord, map_mul, map_inv, ih]

theorem closure_image_solvable_iff {G H : Type*} [Group G] [Group H]
    (f : G →* H) [Group.IsSolvable f.ker] (t : Set G) :
    Group.IsSolvable (Subgroup.closure (f '' t)) ↔
      Group.IsSolvable (Subgroup.closure t) := by
  rw [← MonoidHom.map_closure]
  let J := Subgroup.closure t
  let g := f.subgroupMap J
  constructor
  · intro hs
    let i : g.ker →* f.ker :=
      (J.subtype.comp g.ker.subtype).codRestrict f.ker (fun x => by
        exact congrArg Subtype.val x.property)
    have hi : Function.Injective i := by
      intro x y h
      apply g.ker.subtype_injective
      apply J.subtype_injective
      exact congrArg f.ker.subtype h
    let : Group.IsSolvable g.ker := Group.isSolvable_of_isSolvable_injective hi
    exact Group.isSolvable_of_ker_le_range g.ker.subtype g (by simp)
  · intro hs
    exact Group.isSolvable_of_surjective (f.subgroupMap_surjective J)

theorem finite_nonsolvable_conjugate_family_image {G H : Type*} [Group G] [Group H]
    (f : G →* H) [Group.IsSolvable f.ker] {a : G} {t : Set G} (ht : t.Finite)
    (hc : t ⊆ Group.conjugatesOfSet ({a} : Set G))
    (hn : ¬ Group.IsSolvable (Subgroup.closure t)) :
    (f '' t).Finite ∧
      f '' t ⊆ Group.conjugatesOfSet ({f a} : Set H) ∧
      ¬ Group.IsSolvable (Subgroup.closure (f '' t)) := by
  refine ⟨ht.image f, ?_, fun hs => hn ((closure_image_solvable_iff f t).mp hs)⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨b, hb, hbx⟩ := Group.mem_conjugatesOfSet_iff.mp (hc hx)
  rw [Set.mem_singleton_iff.mp hb] at hbx
  obtain ⟨g, hg⟩ := isConj_iff.mp hbx
  refine Group.mem_conjugatesOfSet_iff.mpr ⟨f a, by simp, isConj_iff.mpr ⟨f g, ?_⟩⟩
  simpa only [map_mul, map_inv] using congrArg f hg

theorem quotient_obstruction_of_nonsolvable_conjugate_family {G : Type} [Group G]
    (K : Subgroup G) [K.Normal] [Group.IsSolvable K] {a : G}
    (ha : ∀ x : G, engelWord a x 4 = 1) {t : Set G} (ht : t.Finite)
    (hc : t ⊆ Group.conjugatesOfSet ({a} : Set G))
    (hn : ¬ Group.IsSolvable (Subgroup.closure t)) :
    (∀ x : G ⧸ K, engelWord (QuotientGroup.mk' K a) x 4 = 1) ∧
    ∃ u : Set (G ⧸ K), u.Finite ∧
      u ⊆ Group.conjugatesOfSet ({QuotientGroup.mk' K a} : Set (G ⧸ K)) ∧
      ¬ Group.IsSolvable (Subgroup.closure u) := by
  let f := QuotientGroup.mk' K
  have hker : f.ker = K := QuotientGroup.ker_mk' K
  let : Group.IsSolvable f.ker := hker.symm ▸ inferInstanceAs (Group.IsSolvable K)
  refine ⟨?_, f '' t, finite_nonsolvable_conjugate_family_image f ht hc hn⟩
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K x
  rw [← map_engel_word f, ha y, map_one]

theorem quotient_witness_of_nonsolvable_conjugate_family {G : Type} [Group G]
    (K : Subgroup G) [K.Normal] [Group.IsSolvable K] {a : G}
    (ha : ∀ x : G, engelWord a x 4 = 1) {t : Set G} (ht : t.Finite)
    (hc : t ⊆ Group.conjugatesOfSet ({a} : Set G))
    (hn : ¬ Group.IsSolvable (Subgroup.closure t)) :
    (∀ x : G ⧸ K, engelWord (QuotientGroup.mk' K a) x 4 = 1) ∧
    ¬ locallyNilpotentGroup
      (Subgroup.normalClosure ({QuotientGroup.mk' K a} : Set (G ⧸ K))) := by
  obtain ⟨right, u, finiteU, conjugates, notSolvable⟩ :=
    quotient_obstruction_of_nonsolvable_conjugate_family K ha ht hc hn
  refine ⟨right, fun locallyNilpotent => notSolvable ?_⟩
  let N := Subgroup.normalClosure ({QuotientGroup.mk' K a} : Set (G ⧸ K))
  let U := N.subtype ⁻¹' u
  have finiteLift : U.Finite := finiteU.preimage N.subtype_injective.injOn
  have image : N.subtype '' U = u := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxN : x ∈ N := Subgroup.conjugatesOfSet_subset_normalClosure (conjugates hx)
      exact ⟨⟨x, hxN⟩, hx, rfl⟩
  let : Group.IsNilpotent (Subgroup.closure U) := locallyNilpotent U finiteLift
  have hmap := Group.nilpotent_of_surjective _
    (N.subtype.subgroupMap_surjective (Subgroup.closure U))
  rw [MonoidHom.map_closure, image] at hmap
  let : Group.IsNilpotent (Subgroup.closure u) := hmap
  infer_instance

end RightFourEngel

#print axioms RightFourEngel.closure_image_solvable_iff
#print axioms RightFourEngel.quotient_witness_of_nonsolvable_conjugate_family
