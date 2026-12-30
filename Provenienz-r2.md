# Andante · Mathlib · Revision 2

**Karl Spencer-Buff und Michael Körner**

## Eigenbeitrag und Herkunft

In *Quartett*, *Opera* und *Andante* wurde das Fensterverfahren eigenständig entwickelt. Über das Vorzeichen der Residuen und das einseitige Defizit der Einsklasse wird die rechte Nullstellenabszisse bestimmt. Durch die Vierteldrehung werden die Taylorordnungen $4j+3$ ausgewählt. An den Spencer-Polynomen wird gezeigt, wie sich beim Abschneiden ein einzelner Randkoeffizient isolieren lässt.

Zur adversariellen Schärfung und Prüfung der Argumente wurde KI eingesetzt. Die Unterstützung bei der Ausarbeitung und Formalisierung ist in den Begleittexten ausgewiesen.

**Proprietätsvermerk.** Die interne Entwicklungsdokumentation wird proprietär geführt. Für die öffentliche Fassung wurden die internen Belege und ihre Zuordnung zu den einzelnen Arbeitsständen ausgelassen. Die im Repository ausgewiesenen Lizenzen und Quellenhinweise werden unverändert beibehalten.

## Formale Reichweite

Im [Codepaket](Andante-vAlpha-r2-Code.zip) werden die acht Projektmodule, der Lean-Prüfer und die numerischen Belege der Mathlib-Ausgabe bereitgestellt. Mit Lean 4.35.0 und Mathlib wurden 42 Sätze mit 63 008 Einträgen im gemeinsamen Abhängigkeitsschluss geprüft. Die Voraussetzungen der beiden formalen Übertragungen sind im README des Lean-Archivs aufgeführt.

Vom direkten Dirichlet-Beweis im [früheren Belegarchiv](Andante-vAlpha-Belege.zip) ist die Herleitung über allgemeine Zahlkörper zu unterscheiden. Im direkten Weg werden Gitter- und Dichtelemmata der kompakten Alpöge–Claude-Formalisierung verwendet. Die vier Vergleichssätze des allgemeinen Zahlkörperwegs werden dafür nicht benötigt. Die Quellenhinweise in [NOTICE](NOTICE) und die [frühere Prüfanleitung](Andante.md) werden beibehalten.

## Reproduktion

Nach dem Entpacken des Codepakets werden zuerst die zwei Originalarchive und ihre 32 Einträge mit dem signierten Ausgabemanifest abgeglichen. Der Prüfanker ist unabhängig von der zu prüfenden Kopie zu beziehen. Für die Signaturprüfung werden Python 3 und OpenSSL mit Ed25519, ML-DSA-87 und beiden SLH-DSA-Varianten benötigt.

```sh
python3 -IB pruefe_auszug.py --pin "$ANDANTE_PIN"
unzip Andante-vAlpha-Lean.zip -d Lean
unzip Andante-vAlpha-Belege.zip -d Belege
(cd Lean && lake build AndanteFenster && lake env lean --run Pruefung.lean)
(cd Belege && python3 -B pruefen.py)
```

Der Referenzlauf der numerischen Prüfung wurde mit Python 3.15.2 und python-flint 0.9.0 durchgeführt. Für den Artikel, die TeX-Quellen und die übrigen Bestandteile der Ausgabe wird das vollständige Ausgabepaket benötigt.
