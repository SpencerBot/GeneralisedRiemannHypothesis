# Erneute Kernelprüfung des Versands vom 30. Dezember 2026

Geprüft wurde der Lean-Anteil von `Andante-vAlpha-Belege.zip`, SHA-256
`1598f85fa2aab333144244d62bd4f259ba8d58f587e29c186c3ba433f2379cd7`.
Die beiden Projekte haben verschiedene Lean-Versionen. Ihre logischen Abhängigkeiten wurden getrennt aus jeweils leerer Kernelumgebung erneut geprüft. Bei allen vier Zielen traten insgesamt nur `propext`, `Quot.sound` und `Classical.choice` als Axiome auf. Die Größen beider Abschlüsse dürfen wegen möglicher Überschneidungen nicht als Anzahl verschiedener Sätze addiert werden.

| Prüfgröße | Dirichlet | Zahlkörper |
|---|---:|---:|
| Lean | 4.35.0 | 4.34.1 |
| Im Versand enthaltene Projektmodule ohne Prüfprogramm | 804 | 1 017 |
| Neu übersetzte Projektmodule | 4 | 1 |
| Projektmodule im Importbaum der Ziele | 803 | 1 017 |
| Projektmodule mit mindestens einem Eintrag im Beweisabschluss | 803 | 948 |
| Einträge aus Projektmodulen einschließlich übernommener Bibliotheken | 37 639 | 21 509 |
| Einträge aus Mathlib | 160 686 | 99 281 |
| Einträge aus Lean und weiteren Paketen | 9 566 | 8 412 |
| Im Kernel erneut geprüfte Einträge | 207 891 | 129 202 |

Ein Eintrag bezeichnet eine im Prüfprogramm gesammelte Deklaration. Die Programme behandeln die Quotientenkonstruktion als einen Eintrag. Der Abschluss enthält auch Definitionen und Typen. Die Nachprüfung bezieht sich auf die präzisen Typen der ausgewählten Sätze. Sie prüft weder die Gleichwertigkeit aller Aussagen in der PDF mit diesen Typen noch die Herkunftsidee eines Beweises.

## Beweisziele und Befund

Unter Lean 4.35.0 wurden `FromRows`, `Shared`, `Corollary` und separat `Knoten` aus den Versandquellen übersetzt. Das mitgelieferte `Replay.lean` prüfte die gemeinsame Beweisabhängigkeit von `DirichletERH.LFunction_eq_zero_re`, `DirichletERH.riemannHypothesis` und `DirichletERH.product_line`. Die erste Aussage betrifft alle Dirichlet-Charaktere bei positivem Modul im offenen kritischen Streifen. Die zweite hat den Mathlib-Typ `RiemannHypothesis`. Die dritte setzt unter anderem analytische Fortsetzbarkeit, eine endliche Produktidentität rechts von 1 und das Nichtverschwinden des Korrekturfaktors am untersuchten Punkt voraus. Die Interpolation in `Knoten` steht außerhalb dieses Abschlusses.

Unter Lean 4.34.1 wurde `Dedekind` aus der Versandquelle übersetzt. `ReplayDedekind.lean` prüfte den Abschluss von `Andante.dedekindZeta_criticalLine`. Zu jedem Zahlkörper wird eine ganze Funktion behauptet, die bei 1 nicht verschwindet und rechts von 1 mit dem Produkt aus s−1 und der Dedekind-Zetafunktion übereinstimmt. Ihre Streifennullstellen liegen auf der Mittellinie. Das Protokoll weist die vier verwendeten arithmetischen Eingaben und zwei ausgeschlossene fertige Schlüsse aus. Das importierte Modul `Comparison.CriticalLine` liefert im ermittelten Abschluss keinen eigenen Eintrag.

Die neu erzeugten Replay-Protokolle stimmen byteweise mit den im Versand hinterlegten Protokollen überein. Das Dirichlet-Projekt baut auf der kompakten Bearbeitung von Alpöges Argument durch Anthropic auf. Die Zahlkörperrechnung nutzt Beweise aus `openai/math`. Durch die Auswahl eigener Schlussschritte bleiben diese Abhängigkeiten bestehen.

## Abgleich der Build-Grundlage

Die Paketstände der beiden Manifeste wurden mit den lokalen Git-Revisionen verglichen. Jede versionierte Lean-Quelldatei der lokalen Mathlib-Arbeitsbäume wurde byteweise mit ihrem Git-Objekt abgeglichen. Der erste Baum umfasst 9 220, der zweite 9 112 solche Dateien. `Mathlib.json` enthält den jeweiligen SHA-256-Sammelwert. Eingabe ist in lexikographischer Pfadreihenfolge jeweils der relative UTF-8-Pfad, ein Nullbyte und der 32-Byte-SHA-256-Wert des Inhalts.

- [Mathlib für Lean 4.35.0](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
- [Mathlib für Lean 4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)

Für jedes importierte Mathlib-Modul wurden die Hauptdatei sowie die Server- und privaten Zusätze mit den im lokalen Lake-Protokoll verzeichneten Hashwerten verglichen. Alle 25 875 bzw. 25 590 Werte stimmten überein. `MathlibObjects.json` enthält den Sammelwert nach derselben SHA-256-Regel, mit relativen Pfaden unter `.lake/build/lib/lean` in komponentenweiser Pfadsortierung. Die lokalen Lake-Hashwerte sind Baukontrollen. Sie leisten keine unabhängige kryptographische Beglaubigung des Übersetzungswegs vom Quelltext zum Objektcode.

Für die 800 weiterverwendeten Dirichlet-Module stimmen die Versandquellen byteweise mit den Quellen des protokollierten Baus überein. 788 davon stimmen mit dem lokalen Ursprungsarchiv überein. Zwölf Bearbeitungen stimmen mit den damals protokollierten SHA-256-Werten überein. Modulnamen, Bauprotokolle und der frühere Modulreplay ordnen die vorhandenen Objekte zu. Der damalige Modulreplay weist keine separaten SHA-256-Werte der Binärdateien aus. Ihre heutigen Werte stehen in `Module.tsv`.

Für die 1 016 übernommenen Zahlkörpermodule wurden die Versandquellen byteweise mit dem Bauverzeichnis verglichen. Zu jeder Quelle und zu den 2 882 zugehörigen Objekten einschließlich der Server- und privaten Zusätze wurden die Lake-Hashwerte neu berechnet und mit den Bauprotokollen verglichen. `LakeTrace.tsv` ergänzt die SHA-256-Werte. Bei den vier neu übersetzten Modulen mit früherem Objekt stimmen auch die Objektdateien byteweise überein.

Die Bibliotheken wurden aus bestehenden Builds gelesen. Eine vollständige Neuübersetzung aller Bibliotheken wurde nicht durchgeführt. Die Kernelprüfung kontrolliert die Typisierung der geladenen Beweise. Sie ersetzt weder den Vertrauensanker des lokalen Lean-Binärprogramms noch einen reproduzierbaren Neubau der gesamten Werkzeugkette.

## Nachvollziehen

Im jeweiligen Projektverzeichnis mit passender Toolchain und bereitgestellten Abhängigkeiten können die mitgelieferten Prüfprogramme nach einem Neubau ausgeführt werden.

```sh
# Dirichlet
lake build Corollary Knoten
lake env lean --run Replay.lean LFunction_eq_zero_re riemannHypothesis product_line

# Zahlkoerper
lake build Dedekind
lake env lean --run ReplayDedekind.lean
```

Die Datei `Lauf.json` dokumentiert Versionen, Zeiten und Prüfsummen dieses lokalen Durchlaufs. In `Module.tsv` steht pro Projektmodul der SHA-256-Wert der Quelle und des Hauptobjekts. `Ursprung.tsv` ordnet den Einträgen ihres Beweisabschlusses die Module zu. Der Zusatzleser `Origins.lean` zählt sie getrennt vom Kernelreplay. Die Ausgabe des Zusatzlesers ist eine Abhängigkeitsanalyse. Die Entscheidung über die Gültigkeit im Kernel stammt aus den beiden unveränderten Replay-Programmen. `TraceHash.lean` ist ein Hilfsprogramm für die lokale Lake-Kontrolle. Als Eingabe dient eine Textdatei `TraceInputs.txt` mit einem lokalen Quell- oder Objektpfad pro Zeile. Die Pfade sind installationsabhängig.
